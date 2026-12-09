//! Runs the claims on production's hash (SHA-256), commitment (the BMT) and codec (tables of
//! Reed-Solomon codewords) through [`fuzz::check`], and compares the model's decode with
//! production's.

use super::{
    super::{Chunk as ProductionChunk, rules},
    claims::inputs,
    environment::model::code::mds,
    fuzz::{
        self, CONFIGS, Claim, check, checked, codeword, commit, decode_with_production,
        honest_claims, params, select, subsets, table, tamper,
    },
};
use commonware_cryptography::Sha256;
use commonware_invariants::minifuzz;
use commonware_parallel::Sequential;

const LENGTHS: [usize; 5] = [0, 1, 5, 33, 100];

fn payload(len: usize, seed: u8) -> Vec<u8> {
    (0..len)
        .map(|i| (i as u8).wrapping_mul(31) ^ seed)
        .collect()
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
        let honest = codeword(total, min, &data);
        let model = table(&[honest.clone(), codeword(total, min, &other)], k);
        assert!(mds(&model.words, n, k));

        let (root, chunks) = rules::encode(&model, total, min, &data[..]).ok().unwrap();
        let sets = (k..=n)
            .flat_map(|size| subsets(n, size))
            .collect::<Vec<_>>();
        for set in &sets {
            for claim in honest_claims(&model, total, min, &data, &honest, set) {
                assert!(check(&model, &claim));
            }
            let reversed = set.iter().rev().map(|&i| i as u16).collect::<Vec<_>>();
            assert!(check(
                &model,
                &Claim::EncodedShardsDecode(inputs::EncodedShardsDecode {
                    params: params(total, min),
                    data: data.clone(),
                    indices: reversed,
                })
            ));
            let selected = select(&chunks, set);
            let checked = checked(&model, total, &root, &selected);
            assert_eq!(
                rules::decode(&model, total, min, &root, &checked).ok(),
                Some(data.clone())
            );
            for other_set in &sets {
                assert!(check(
                    &model,
                    &Claim::TwoDecodes(inputs::TwoDecodes {
                        params: params(total, min),
                        root,
                        a: select(&chunks, set),
                        b: select(&chunks, other_set),
                    })
                ));
            }

            // A repeated shard.
            let mut repeated = checked.clone();
            repeated.push(checked[0].clone());
            assert!(rules::decode(&model, total, min, &root, &repeated).is_err());
        }
        for i in 0..n {
            for j in 0..n {
                assert!(check(
                    &model,
                    &Claim::CheckBinds(inputs::CheckBinds {
                        total,
                        root,
                        index: i as u16,
                        a: select(&chunks, &[i]).remove(0),
                        b: select(&chunks, &[j]).remove(0),
                    })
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
            assert!(mds(&model.words, n, k));
            let (root, chunks) = commit(&forged);
            for size in k..=n {
                for set in subsets(n, size) {
                    let indices = set.iter().map(|&i| i as u16).collect::<Vec<_>>();
                    assert!(check(
                        &model,
                        &Claim::ForgedCodewordFails(inputs::ForgedCodewordFails {
                            params: params(total, min),
                            values: forged.clone(),
                            indices,
                        })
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
        .test(fuzz::fuzz);
}
