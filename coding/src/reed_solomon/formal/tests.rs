//! Runs the claims on production's hash (SHA-256), commitment (the BMT) and codec (tables of
//! Reed-Solomon codewords), and compares the model's decode with production's.

use super::{
    super::{
        CheckedChunk, Chunk as ProductionChunk, Production, decode as production_decode,
        rules::{self, Backend as _, Chunk},
    },
    claims,
    harness::{CheckedShard, check_all},
    model::{self, Commitment, Digest, Hash, Model},
};
use crate::reed_solomon::BufPayload;
use commonware_cryptography::{Hasher as _, Sha256, sha256::Digest as Sha256Digest};
use commonware_invariants::minifuzz;
use commonware_parallel::Sequential;
use commonware_storage::bmt::{self, Builder};

/// SHA-256 over a shard.
struct Sha;

impl Hash for Sha {
    fn hash(&self, bytes: &[u8]) -> Digest {
        Sha256::hash(&[bytes]).0
    }
}

/// Production's BMT over SHA-256.
struct Bmt;

impl Commitment for Bmt {
    type Tree = bmt::Tree<Sha256Digest>;
    type Proof = bmt::Proof<Sha256Digest>;

    fn build(&self, digests: &[Digest]) -> Self::Tree {
        let mut builder = Builder::<Sha256>::new(digests.len());
        for digest in digests {
            builder.add(&Sha256Digest(*digest));
        }
        builder.build()
    }

    fn root(&self, tree: &Self::Tree) -> Digest {
        tree.root().0
    }

    fn prove(&self, tree: &Self::Tree, index: u32) -> Option<Self::Proof> {
        tree.proof(index).ok()
    }

    fn leaves(&self, proof: &Self::Proof) -> u32 {
        proof.leaf_count
    }

    fn verify(&self, proof: &Self::Proof, index: u32, digest: &Digest, root: &Digest) -> bool {
        proof
            .verify_element_inclusion::<Sha256>(index, &Sha256Digest(*digest), &Sha256Digest(*root))
            .is_ok()
    }
}

type TestModel = Model<Sha, Bmt>;
type TestChunk = Chunk<Vec<u8>, bmt::Proof<Sha256Digest>>;

const CONFIGS: [(u16, u16); 5] = [(2, 1), (4, 2), (5, 3), (6, 2), (7, 4)];
const LENGTHS: [usize; 5] = [0, 1, 5, 33, 100];

fn production() -> Production<'static, Sha256, Sequential> {
    Production::new(&Sequential)
}

fn payload(len: usize, seed: u8) -> Vec<u8> {
    (0..len)
        .map(|i| (i as u8).wrapping_mul(31) ^ seed)
        .collect()
}

/// The canonical codeword of `data`, computed by production's codec.
fn codeword(total: u16, min: u16, data: &[u8]) -> Vec<Vec<u8>> {
    let (k, m) = (usize::from(min), usize::from(total - min));
    let shard_len = rules::canonical_shard_len(data.len(), k);
    let padded = rules::prepare_data(BufPayload(data), k, shard_len);
    let backend = production();
    let originals = backend.split(padded, k, shard_len);
    let recoveries = backend.encode(k, m, &originals).unwrap();
    originals
        .iter()
        .chain(recoveries.iter())
        .map(|shard| shard.to_vec())
        .collect()
}

/// The codeword production's codec recovers from the positions of `values` in `subset`.
fn interpolate(values: &[Vec<u8>], k: usize, subset: &[usize]) -> Vec<Vec<u8>> {
    let m = values.len() - k;
    let backend = production();
    let originals = subset
        .iter()
        .filter(|&&i| i < k)
        .map(|&i| (i, values[i].clone().into()))
        .collect::<Vec<_>>();
    let recoveries = subset
        .iter()
        .filter(|&&i| i >= k)
        .map(|&i| (i - k, values[i].clone().into()))
        .collect::<Vec<_>>();
    let word = if originals.len() == k {
        let originals = originals
            .into_iter()
            .map(|(_, shard)| shard)
            .collect::<Vec<_>>();
        let recoveries = backend.encode(k, m, &originals).unwrap();
        originals.into_iter().chain(recoveries).collect::<Vec<_>>()
    } else {
        backend.recover(k, m, &originals, &recoveries).unwrap()
    };
    word.iter().map(|shard| shard.to_vec()).collect()
}

/// Every subset of `0..n` of size `size`, in increasing order.
fn subsets(n: usize, size: usize) -> Vec<Vec<usize>> {
    (0u32..1 << n)
        .filter(|mask| mask.count_ones() as usize == size)
        .map(|mask| (0..n).filter(|i| mask & (1 << i) != 0).collect())
        .collect()
}

/// A table of every codeword production recovers from `k` positions of one of `words`.
fn table(words: &[Vec<Vec<u8>>], k: usize) -> TestModel {
    let mut all = Vec::new();
    for word in words {
        for subset in subsets(word.len(), k) {
            let interpolated = interpolate(word, k, &subset);
            if !all.contains(&interpolated) {
                all.push(interpolated);
            }
        }
    }
    Model {
        words: all,
        hasher: Sha,
        commitment: Bmt,
    }
}

/// The commitment to `values` and their chunks.
fn commit(values: &[Vec<u8>]) -> (Digest, Vec<TestChunk>) {
    let digests = values
        .iter()
        .map(|value| Sha.hash(value))
        .collect::<Vec<_>>();
    let tree = Bmt.build(&digests);
    let chunks = values
        .iter()
        .enumerate()
        .map(|(i, value)| Chunk {
            shard: value.clone(),
            index: i as u16,
            proof: Bmt.prove(&tree, i as u32).unwrap(),
        })
        .collect();
    (Bmt.root(&tree), chunks)
}

fn select(chunks: &[TestChunk], indices: &[usize]) -> Vec<TestChunk> {
    indices
        .iter()
        .map(|&i| Chunk {
            shard: chunks[i].shard.clone(),
            index: chunks[i].index,
            proof: chunks[i].proof.clone(),
        })
        .collect()
}

fn checked(
    model: &TestModel,
    total: u16,
    root: &Digest,
    chunks: &[TestChunk],
) -> Vec<CheckedShard> {
    check_all(model, total, root, chunks).expect("chunks must check")
}

/// Production's decode of `indices` of `values`, committed with production's BMT.
fn decode_with_production(
    total: u16,
    min: u16,
    values: &[Vec<u8>],
    indices: &[usize],
) -> Option<Vec<u8>> {
    let (root, chunks) = commit(values);
    let checked = indices
        .iter()
        .map(|&i| {
            let chunk = &chunks[i];
            let chunk =
                ProductionChunk::new(chunk.shard.clone().into(), chunk.index, chunk.proof.clone());
            <crate::ReedSolomon<Sha256> as crate::Scheme>::check(
                &crate::Config {
                    minimum_shards: min.try_into().unwrap(),
                    extra_shards: (total - min).try_into().unwrap(),
                },
                &Sha256Digest(root),
                i as u16,
                &chunk,
                &Sequential,
            )
            .unwrap()
        })
        .collect::<Vec<CheckedChunk<Sha256>>>();
    production_decode::<Sha256, _>(total, min, &Sha256Digest(root), checked.iter(), &Sequential)
        .ok()
}

fn tamper(values: &[Vec<u8>], position: usize) -> Vec<Vec<u8>> {
    let mut values = values.to_vec();
    values[position][0] ^= 1;
    values
}

#[test]
fn the_model_commits_like_production() {
    for (total, min) in CONFIGS {
        for len in LENGTHS {
            let data = payload(len, 7);
            let model = table(&[codeword(total, min, &data)], usize::from(min));
            let (root, chunks) = rules::encode(&model, total, min, &data[..]).ok().unwrap();
            let (expected, shards) =
                super::super::encode::<Sha256, _>(total, min, &data[..], &Sequential).unwrap();
            assert_eq!(root, expected.0);
            for (chunk, shard) in chunks.iter().zip(shards) {
                assert_eq!(
                    ProductionChunk::new(
                        chunk.shard.clone().into(),
                        chunk.index,
                        chunk.proof.clone()
                    ),
                    shard
                );
            }
        }
    }
}

#[test]
fn claims_hold_on_honest_encodings() {
    for (total, min) in CONFIGS {
        let (n, k) = (usize::from(total), usize::from(min));
        let data = payload(LENGTHS[3], 1);
        let other = payload(LENGTHS[2], 2);
        let model = table(
            &[codeword(total, min, &data), codeword(total, min, &other)],
            k,
        );
        assert!(model::mds(&model.words, n, k));
        assert!(claims::encoded_shards_check(&model, total, min, &data));

        let (root, chunks) = rules::encode(&model, total, min, &data[..]).ok().unwrap();
        let (other_root, other_chunks) =
            rules::encode(&model, total, min, &other[..]).ok().unwrap();
        let sets = (k..=n)
            .flat_map(|size| subsets(n, size))
            .collect::<Vec<_>>();
        for set in &sets {
            let indices = set.iter().map(|&i| i as u16).collect::<Vec<_>>();
            let reversed = indices.iter().rev().copied().collect::<Vec<_>>();
            assert!(claims::encoded_shards_decode(
                &model, total, min, &data, &indices
            ));
            assert!(claims::encoded_shards_decode(
                &model, total, min, &data, &reversed
            ));
            let selected = select(&chunks, set);
            let checked = checked(&model, total, &root, &selected);
            assert_eq!(
                rules::decode(&model, total, min, &root, &checked).ok(),
                Some(data.clone())
            );
            assert!(claims::decode_commits_canonically(
                &model, total, min, &root, &selected
            ));
            assert!(claims::forged_codeword_fails(
                &model,
                total,
                min,
                &codeword(total, min, &data),
                &indices
            ));
            let order = (0..set.len()).rev().collect::<Vec<_>>();
            assert!(claims::decode_ignores_order(
                &model, total, min, &root, &checked, &order
            ));
            for other_set in &sets {
                let second = select(&chunks, other_set);
                assert!(claims::decodes_agree(
                    &model, total, min, &root, &selected, &second
                ));
                assert!(claims::decoding_is_all_or_nothing(
                    &model, total, min, &root, &selected, &second
                ));
            }

            // A shard of another encoding, checked against its own commitment.
            let mut commitments = vec![root; set.len()];
            let mut mixed = selected;
            commitments[0] = other_root;
            mixed[0] = select(&other_chunks, &set[..1]).remove(0);
            assert!(claims::decode_rejects_other_commitments(
                &model,
                total,
                min,
                &root,
                &commitments,
                &mixed
            ));

            // A repeated shard.
            let mut repeated = checked.clone();
            repeated.push(checked[0].clone());
            let last = repeated.len() - 1;
            assert!(rules::decode(&model, total, min, &root, &repeated).is_err());
            assert!(claims::decode_rejects_duplicates(
                &model, total, min, &root, &repeated, 0, last
            ));
        }
        for i in 0..n {
            for j in 0..n {
                assert!(claims::check_binds(
                    &model, total, &root, i as u16, &chunks[i], &chunks[j]
                ));
            }
        }
    }
}

#[test]
fn forged_codewords_fail() {
    for (total, min) in CONFIGS {
        let (n, k) = (usize::from(total), usize::from(min));
        let honest = codeword(total, min, &payload(LENGTHS[3], 3));
        for position in 0..n {
            let forged = tamper(&honest, position);
            let model = table(&[honest.clone(), forged.clone()], k);
            assert!(model::mds(&model.words, n, k));
            let (root, chunks) = commit(&forged);
            for size in k..=n {
                for set in subsets(n, size) {
                    let indices = set.iter().map(|&i| i as u16).collect::<Vec<_>>();
                    assert!(claims::forged_codeword_fails(
                        &model, total, min, &forged, &indices
                    ));
                    let checked = checked(&model, total, &root, &select(&chunks, &set));
                    let decoded = rules::decode(&model, total, min, &root, &checked).ok();
                    assert_eq!(decoded, None, "a forged codeword decodes");
                    assert_eq!(decode_with_production(total, min, &forged, &set), None);
                }
            }
        }
    }
}

#[test]
fn model_decodes_like_production() {
    for (total, min) in CONFIGS {
        let (n, k) = (usize::from(total), usize::from(min));
        for len in LENGTHS {
            let honest = codeword(total, min, &payload(len, 5));
            let mut cases = vec![honest.clone()];
            cases.extend((0..n).map(|position| tamper(&honest, position)));
            for values in cases {
                let model = table(std::slice::from_ref(&values), k);
                let (root, chunks) = commit(&values);
                for size in k..=n {
                    for set in subsets(n, size) {
                        let checked = checked(&model, total, &root, &select(&chunks, &set));
                        assert_eq!(
                            rules::decode(&model, total, min, &root, &checked).ok(),
                            decode_with_production(total, min, &values, &set),
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn minifuzz_claims() {
    minifuzz::Builder::default()
        .with_search_limit(512)
        .test(|u| {
            let (total, min) = CONFIGS[u.choose_index(CONFIGS.len())?];
            let (n, k) = (usize::from(total), usize::from(min));
            let len = u.int_in_range(0..=64)?;
            let data = u.bytes(len)?.to_vec();
            let honest = codeword(total, min, &data);
            let position = u.choose_index(n)?;
            let forged = if u.arbitrary()? {
                tamper(&honest, position)
            } else {
                honest.clone()
            };
            let model = table(&[honest, forged.clone()], k);
            let mut indices = (0..total).collect::<Vec<_>>();
            let size = u.int_in_range(k..=n)?;
            for i in 0..size {
                let j = i + u.choose_index(n - i)?;
                indices.swap(i, j);
            }
            indices.truncate(size);
            assert!(model::mds(&model.words, n, k));
            assert!(claims::encoded_shards_check(&model, total, min, &data));
            assert!(claims::encoded_shards_decode(
                &model, total, min, &data, &indices
            ));
            assert!(claims::forged_codeword_fails(
                &model, total, min, &forged, &indices
            ));
            let (root, chunks) = commit(&forged);
            let set = indices.iter().map(|&i| usize::from(i)).collect::<Vec<_>>();
            let selected = select(&chunks, &set);
            assert!(claims::decode_commits_canonically(
                &model, total, min, &root, &selected
            ));
            assert!(claims::decodes_agree(
                &model,
                total,
                min,
                &root,
                &selected,
                &select(&chunks, &set[..k])
            ));
            assert!(claims::decoding_is_all_or_nothing(
                &model,
                total,
                min,
                &root,
                &selected,
                &select(&chunks, &set[..k])
            ));
            Ok(())
        });
}
