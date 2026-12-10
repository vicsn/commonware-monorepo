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
        formal::{claims::terms::is_collision, environment::extract::extract_root},
        proof::element::{Nodes, root_digest},
    },
};
use terms::{fits, fixed_sizes, is_commit, prefix_conflict, same_operation};

/// **Different keyless operations have different variable encodings.** (Safety.) Two different
/// keyless operations `input.a` and `input.b`, given by the encodings of their parts, have
/// different variable encodings, as production's `frame::keyless_variable` writes them, unless
/// the metadata of two commits are encodings of which one is a proper prefix of the other: a
/// value codec that is not prefix-free. Nothing is assumed about the codecs of values or floors.
/// The database's root commits to these bytes, so two operations with one encoding would share
/// every proof; `value_binding` relies on it. A frame that left out the tag or the metadata's
/// presence would break it, as an append's value could then read as a commit.
/// Depends 69% on trusted code (statement 43%, assumptions 2%, plumbing 24%) of 128 lines.
pub(crate) fn variable_injective(input: &inputs::VariableInjective) -> bool {
    let a = &input.a;
    let b = &input.b;
    if !fits(a) || !fits(b) {
        return true;
    }
    if same_operation(a, b) {
        return true;
    }
    if !bytes_eq(&variable(a), &variable(b)) {
        return true;
    }
    prefix_conflict(a, b)
}

/// **Different keyless operations have different fixed encodings.** (Safety.) Two different keyless
/// operations `input.a` and `input.b` whose values have `input.value_size` bytes and whose floors
/// have 8 bytes, as the fixed codecs write them, have different fixed encodings, as production's
/// `frame::keyless_fixed` writes them. A fixed-size
/// database's root commits to these bytes, so two operations with one encoding would share every
/// proof. A commit without metadata is padded with zeros, so a frame without a presence marker
/// would give it the encoding of a commit with all-zero metadata.
/// Depends 61% on trusted code (statement 34%, assumptions 3%, plumbing 24%) of 123 lines.
pub(crate) fn fixed_injective(input: &inputs::FixedInjective) -> bool {
    let value_size = input.value_size;
    let a = &input.a;
    let b = &input.b;
    if !fits(a) || !fits(b) || !fixed_sizes(a, value_size) || !fixed_sizes(b, value_size) {
        return true;
    }
    if same_operation(a, b) {
        return true;
    }
    !bytes_eq(&fixed(a, value_size), &fixed(b, value_size))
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
/// Depends 48% on trusted code (statement 18%, assumptions 1%, plumbing 29%) of 601 lines.
pub(crate) fn value_binding<N: Nodes>(nodes: &N, input: &inputs::ValueBinding<N::Digest>) -> bool
where
    N::Digest: AsRef<[u8]>,
{
    let location = input.location;
    let oa = &input.a.operation;
    let na = input.a.proof.leaves;
    let ia = input.a.proof.inactive;
    let da: &[N::Digest] = &input.a.proof.digests;
    let ob = &input.b.operation;
    let nb = input.b.proof.leaves;
    let ib = input.b.proof.inactive;
    let db: &[N::Digest] = &input.b.proof.digests;
    // Parts this long and slices of `usize::MAX` digests cannot exist.
    if !fits(oa) || !fits(ob) || da.len() == usize::MAX || db.len() == usize::MAX {
        return true;
    }
    if same_operation(oa, ob) {
        return true;
    }
    let a = variable(oa);
    let b = variable(ob);
    match (
        root_digest(nodes, na, ia, location, &a, da),
        root_digest(nodes, nb, ib, location, &b, db),
    ) {
        (Ok(ra), Ok(rb)) => {
            if !same(&ra, &rb) {
                return true;
            }
            if bytes_eq(&a, &b) {
                return prefix_conflict(oa, ob);
            }
            match extract_root(nodes, location, &a, na, ia, da, location, &b, nb, ib, db) {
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
/// accepts with the same root, carry the same metadata and floor. Nothing is claimed of a proof
/// whose operation is an append. Otherwise the proofs give a hash
/// collision, or the metadata show that the value codec is not prefix-free. The proofs may claim
/// different sizes, and so different locations. It rules out a server showing a client two
/// different last commits, and so two inactivity floors or metadata, under one root.
/// `root_binding` does not cover it, as the two locations differ: it needs the root's commitment
/// to the size.
/// Depends 49% on trusted code (statement 20%, assumptions 1%, plumbing 28%) of 613 lines.
pub(crate) fn commit_binding<N: Nodes>(nodes: &N, input: &inputs::CommitBinding<N::Digest>) -> bool
where
    N::Digest: AsRef<[u8]>,
{
    let la = input.a.location;
    let oa = &input.a.operation;
    let na = input.a.proof.leaves;
    let ia = input.a.proof.inactive;
    let da: &[N::Digest] = &input.a.proof.digests;
    let lb = input.b.location;
    let ob = &input.b.operation;
    let nb = input.b.proof.leaves;
    let ib = input.b.proof.inactive;
    let db: &[N::Digest] = &input.b.proof.digests;
    if !is_commit(oa) || !is_commit(ob) {
        return true;
    }
    if na == 0 || nb == 0 || la != na - 1 || lb != nb - 1 {
        return true;
    }
    if !fits(oa) || !fits(ob) || da.len() == usize::MAX || db.len() == usize::MAX {
        return true;
    }
    if same_operation(oa, ob) {
        return true;
    }
    let a = variable(oa);
    let b = variable(ob);
    match (
        root_digest(nodes, na, ia, la, &a, da),
        root_digest(nodes, nb, ib, lb, &b, db),
    ) {
        (Ok(ra), Ok(rb)) => {
            if !same(&ra, &rb) {
                return true;
            }
            if na == nb && ia == ib && bytes_eq(&a, &b) {
                return prefix_conflict(oa, ob);
            }
            match extract_root(nodes, la, &a, na, ia, da, lb, &b, nb, ib, db) {
                None => false,
                Some(collision) => is_collision(nodes, &a, &b, collision),
            }
        }
        _ => true,
    }
}
