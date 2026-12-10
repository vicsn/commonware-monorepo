//! The claims about keyless operations: their encoding, and what a proof of one binds. Every
//! function here returns `true` on every input, for every `Nodes` whose operations return; Lean
//! proves it for each function of this module, and fails if one is missing. Each claim takes one
//! input of [`inputs`], after the `Nodes` it runs on if it runs on one.

#[path = "claims/inputs.rs"]
pub(crate) mod inputs;
#[path = "claims/terms.rs"]
pub(crate) mod terms;

use super::environment::harness::{fixed, variable};
use crate::{
    formal_hash::{bytes_eq, same},
    merkle::{
        formal::{
            claims::terms::is_collision,
            environment::extract::{extract_commit, extract_root},
        },
        proof::element::{Nodes, root_digest},
    },
};
use terms::{fits, prefix_conflict, same_operation};

/// **Different keyless operations have different variable encodings.** (Safety.) Two different
/// keyless operations `input.a` and `input.b`, given by the encodings of their parts, have
/// different variable encodings, unless the metadata of two commits are encodings of which one is
/// a proper prefix of the other: a value codec that is not prefix-free. Nothing is assumed about
/// the codecs of values or floors. The database's root commits to these bytes, so two operations
/// with one encoding would share every proof; `value_binding` relies on it. A frame that left out
/// the tag or the metadata's presence would break it, as an append's value could then read as a
/// commit.
/// Depends 80% on trusted code (statement 47%, assumptions 9%, plumbing 24%) of 152 lines.
pub(crate) fn variable_injective(input: &inputs::VariableInjective) -> bool {
    let append_a = input.a.append;
    let value_a: &[u8] = &input.a.value;
    let present_a = input.a.present;
    let floor_a: &[u8] = &input.a.floor;
    let append_b = input.b.append;
    let value_b: &[u8] = &input.b.value;
    let present_b = input.b.present;
    let floor_b: &[u8] = &input.b.floor;
    if !fits(value_a, floor_a) || !fits(value_b, floor_b) {
        return true;
    }
    if same_operation(
        append_a, value_a, present_a, floor_a, append_b, value_b, present_b, floor_b,
    ) {
        return true;
    }
    let a = variable(append_a, value_a, present_a, floor_a);
    let b = variable(append_b, value_b, present_b, floor_b);
    if !bytes_eq(&a, &b) {
        return true;
    }
    prefix_conflict(append_a, value_a, present_a, append_b, value_b, present_b)
}

/// **Different keyless operations have different fixed encodings.** (Safety.) Two different keyless
/// operations `input.a` and `input.b` whose values have `input.value_size` bytes and whose floors
/// have 8 bytes, as the fixed codecs write them, have different fixed encodings. A fixed-size
/// database's root commits to these bytes, so two operations with one encoding would share every
/// proof. A commit without metadata is padded with zeros, so a frame without a presence marker
/// would give it the encoding of a commit with all-zero metadata.
/// Depends 75% on trusted code (statement 35%, assumptions 9%, plumbing 31%) of 139 lines.
pub(crate) fn fixed_injective(input: &inputs::FixedInjective) -> bool {
    let value_size = input.value_size;
    let append_a = input.a.append;
    let value_a: &[u8] = &input.a.value;
    let present_a = input.a.present;
    let floor_a: &[u8] = &input.a.floor;
    let append_b = input.b.append;
    let value_b: &[u8] = &input.b.value;
    let present_b = input.b.present;
    let floor_b: &[u8] = &input.b.floor;
    if !fits(value_a, floor_a)
        || !fits(value_b, floor_b)
        || value_a.len() != value_size
        || value_b.len() != value_size
        || floor_a.len() != 8
        || floor_b.len() != 8
    {
        return true;
    }
    if same_operation(
        append_a, value_a, present_a, floor_a, append_b, value_b, present_b, floor_b,
    ) {
        return true;
    }
    let a = fixed(append_a, value_a, present_a, value_size, floor_a);
    let b = fixed(append_b, value_b, present_b, value_size, floor_b);
    !bytes_eq(&a, &b)
}

/// **A proof under a root fixes the operation at its location.** (Safety.) Two keyless operations
/// at the same `input.location`, given by the encodings of their parts, whose single-operation
/// proofs `input.a` and `input.b` production's `root_digest` accepts with the same root, are the
/// same operation: if a proof verifies `Append(v)` at a location, the operation there is
/// `Append(v)`. Otherwise the proofs give a hash collision, or the metadata of two commits show
/// that the value codec is not prefix-free. Both proofs are the adversary's, including the sizes
/// they claim. It rules out a server substituting another operation at a location, or passing one
/// variant off as the other, which `root_binding` alone does not: it binds bytes, and this claim
/// needs `variable_injective` to bind the operation.
/// Depends 68% on trusted code (statement 20%, assumptions 2%, plumbing 46%) of 625 lines.
pub(crate) fn value_binding<N: Nodes>(nodes: &N, input: &inputs::ValueBinding<N::Digest>) -> bool
where
    N::Digest: AsRef<[u8]>,
{
    let location = input.location;
    let append_a = input.a.parts.append;
    let value_a: &[u8] = &input.a.parts.value;
    let present_a = input.a.parts.present;
    let floor_a: &[u8] = &input.a.parts.floor;
    let na = input.a.proof.leaves;
    let ia = input.a.proof.inactive;
    let da: &[N::Digest] = &input.a.proof.digests;
    let append_b = input.b.parts.append;
    let value_b: &[u8] = &input.b.parts.value;
    let present_b = input.b.parts.present;
    let floor_b: &[u8] = &input.b.parts.floor;
    let nb = input.b.proof.leaves;
    let ib = input.b.proof.inactive;
    let db: &[N::Digest] = &input.b.proof.digests;
    // Parts this long and slices of `usize::MAX` digests cannot exist.
    if !fits(value_a, floor_a)
        || !fits(value_b, floor_b)
        || da.len() == usize::MAX
        || db.len() == usize::MAX
    {
        return true;
    }
    if same_operation(
        append_a, value_a, present_a, floor_a, append_b, value_b, present_b, floor_b,
    ) {
        return true;
    }
    let a = variable(append_a, value_a, present_a, floor_a);
    let b = variable(append_b, value_b, present_b, floor_b);
    match (
        root_digest(nodes, na, ia, location, &a, da),
        root_digest(nodes, nb, ib, location, &b, db),
    ) {
        (Ok(ra), Ok(rb)) => {
            if !same(&ra, &rb) {
                return true;
            }
            if bytes_eq(&a, &b) {
                return prefix_conflict(append_a, value_a, present_a, append_b, value_b, present_b);
            }
            match extract_root(nodes, location, &a, na, ia, da, &b, nb, ib, db) {
                None => false,
                Some(collision) => is_collision(nodes, &a, &b, collision),
            }
        }
        _ => true,
    }
}

/// **Proofs of the last commit under a root agree on its metadata and floor.** (Safety.) Two
/// single-operation proofs `input.a` and `input.b`, each of a commit as the last operation (its
/// location is one less than the leaf count the proof claims), that production's `root_digest`
/// accepts with the same root, carry the same metadata and floor. Otherwise the proofs give a hash
/// collision, or the metadata show that the value codec is not prefix-free. The proofs may claim
/// different sizes, and so different locations. It rules out a server showing a client two
/// different last commits, and so two inactivity floors or metadata, under one root.
/// `root_binding` does not cover it, as the two locations differ: it needs the root's commitment
/// to the size.
/// Depends 71% on trusted code (statement 20%, assumptions 2%, plumbing 49%) of 674 lines.
pub(crate) fn commit_binding<N: Nodes>(nodes: &N, input: &inputs::CommitBinding<N::Digest>) -> bool
where
    N::Digest: AsRef<[u8]>,
{
    let la = input.a.location;
    let metadata_a: &[u8] = &input.a.metadata;
    let present_a = input.a.present;
    let floor_a: &[u8] = &input.a.floor;
    let na = input.a.proof.leaves;
    let ia = input.a.proof.inactive;
    let da: &[N::Digest] = &input.a.proof.digests;
    let lb = input.b.location;
    let metadata_b: &[u8] = &input.b.metadata;
    let present_b = input.b.present;
    let floor_b: &[u8] = &input.b.floor;
    let nb = input.b.proof.leaves;
    let ib = input.b.proof.inactive;
    let db: &[N::Digest] = &input.b.proof.digests;
    if na == 0 || nb == 0 || la != na - 1 || lb != nb - 1 {
        return true;
    }
    if !fits(metadata_a, floor_a)
        || !fits(metadata_b, floor_b)
        || da.len() == usize::MAX
        || db.len() == usize::MAX
    {
        return true;
    }
    if same_operation(
        false, metadata_a, present_a, floor_a, false, metadata_b, present_b, floor_b,
    ) {
        return true;
    }
    let a = variable(false, metadata_a, present_a, floor_a);
    let b = variable(false, metadata_b, present_b, floor_b);
    match (
        root_digest(nodes, na, ia, la, &a, da),
        root_digest(nodes, nb, ib, lb, &b, db),
    ) {
        (Ok(ra), Ok(rb)) => {
            if !same(&ra, &rb) {
                return true;
            }
            if !(na == nb && ia == ib) {
                return match extract_commit(nodes, la, &a, na, ia, da, lb, &b, nb, ib, db) {
                    None => false,
                    Some(collision) => is_collision(nodes, &a, &b, collision),
                };
            }
            if bytes_eq(&a, &b) {
                return prefix_conflict(false, metadata_a, present_a, false, metadata_b, present_b);
            }
            match extract_root(nodes, la, &a, na, ia, da, &b, nb, ib, db) {
                None => false,
                Some(collision) => is_collision(nodes, &a, &b, collision),
            }
        }
        _ => true,
    }
}
