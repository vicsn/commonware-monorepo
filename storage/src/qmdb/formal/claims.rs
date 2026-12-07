//! The claims about keyless operations: their encoding, and what a proof of one binds. Every
//! function here returns `true` on every input, for every `Nodes` whose operations return; Lean
//! proves it for each function of this module, and fails if one is missing.

use super::harness::{fixed, variable};
use crate::merkle::{
    formal::{
        claims::terms::{is_collision, same},
        harness::extract::{extract_commit, extract_root},
    },
    proof::element::{Nodes, root_digest},
};
use terms::{bytes_eq, fits, prefix_conflict, same_operation};

/// **Different keyless operations have different variable encodings.** (Safety.) Two different
/// keyless operations, given by the encodings of their parts, have different variable encodings,
/// unless the metadata of two commits are encodings of which one is a proper prefix of the other: a
/// value codec that is not prefix-free. Nothing is assumed about the codecs of values or floors.
/// The database's root commits to these bytes, so two operations with one encoding would share
/// every proof; `value_binding` relies on it. A frame that left out the tag or the metadata's
/// presence would break it, as an append's value could then read as a commit.
#[allow(clippy::too_many_arguments)]
pub(crate) fn variable_injective(
    append_a: bool,
    value_a: &[u8],
    present_a: bool,
    floor_a: &[u8],
    append_b: bool,
    value_b: &[u8],
    present_b: bool,
    floor_b: &[u8],
) -> bool {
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
/// operations whose values have `value_size` bytes and whose floors have 8 bytes, as the fixed
/// codecs write them, have different fixed encodings. A fixed-size database's root commits to these
/// bytes, so two operations with one encoding would share every proof. A commit without metadata is
/// padded with zeros, so a frame without a presence marker would give it the encoding of a commit
/// with all-zero metadata.
#[allow(clippy::too_many_arguments)]
pub(crate) fn fixed_injective(
    value_size: usize,
    append_a: bool,
    value_a: &[u8],
    present_a: bool,
    floor_a: &[u8],
    append_b: bool,
    value_b: &[u8],
    present_b: bool,
    floor_b: &[u8],
) -> bool {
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
/// at the same `location`, given by the encodings of their parts, whose single-operation proofs
/// production's `root_digest` accepts with the same root, are the same operation: if a proof
/// verifies `Append(v)` at a location, the operation there is `Append(v)`. Otherwise the proofs
/// give a hash collision, or the metadata of two commits show that the value codec is not
/// prefix-free. Both proofs are the adversary's, including the sizes they claim. It rules out a
/// server substituting another operation at a location, or passing one variant off as the other,
/// which `root_binding` alone does not: it binds bytes, and this claim needs `variable_injective`
/// to bind the operation.
#[allow(clippy::too_many_arguments)]
pub(crate) fn value_binding<N: Nodes>(
    nodes: &N,
    location: u64,
    append_a: bool,
    value_a: &[u8],
    present_a: bool,
    floor_a: &[u8],
    na: u64,
    ia: usize,
    da: &[N::Digest],
    append_b: bool,
    value_b: &[u8],
    present_b: bool,
    floor_b: &[u8],
    nb: u64,
    ib: usize,
    db: &[N::Digest],
) -> bool
where
    N::Digest: AsRef<[u8]>,
{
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
/// single-operation proofs, each of a commit as the last operation (its location is one less than
/// the leaf count the proof claims), that production's `root_digest` accepts with the same root,
/// carry the same metadata and floor. Otherwise the proofs give a hash collision, or the metadata
/// show that the value codec is not prefix-free. The proofs may claim different sizes, and so
/// different locations. It rules out a server showing a client two different last commits, and so
/// two inactivity floors or metadata, under one root. `root_binding` does not cover it, as the two
/// locations differ: it needs the root's commitment to the size.
#[allow(clippy::too_many_arguments)]
pub(crate) fn commit_binding<N: Nodes>(
    nodes: &N,
    la: u64,
    metadata_a: &[u8],
    present_a: bool,
    floor_a: &[u8],
    na: u64,
    ia: usize,
    da: &[N::Digest],
    lb: u64,
    metadata_b: &[u8],
    present_b: bool,
    floor_b: &[u8],
    nb: u64,
    ib: usize,
    db: &[N::Digest],
) -> bool
where
    N::Digest: AsRef<[u8]>,
{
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

/// The terms the claims are stated in: byte equality, prefixes and when two operations are the
/// same. Lean checks every function of [`super`] as a claim, so these live in a module of their
/// own.
pub(crate) mod terms {
    /// Whether an operation with these parts can be in memory. Longer parts cannot exist; excluding
    /// them keeps the encoding's length representable.
    pub(crate) const fn fits(value: &[u8], floor: &[u8]) -> bool {
        value.len() <= usize::MAX / 4 && floor.len() <= usize::MAX / 4
    }

    /// Byte-slice equality as a loop, since Aeneas has no model for slice `==`.
    pub(crate) const fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
        if a.len() != b.len() {
            return false;
        }
        let mut i = 0;
        while i < a.len() {
            if a[i] != b[i] {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Whether `a` is a prefix of `b`.
    pub(crate) const fn is_prefix(a: &[u8], b: &[u8]) -> bool {
        if a.len() > b.len() {
            return false;
        }
        let mut i = 0;
        while i < a.len() {
            if a[i] != b[i] {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Whether two operations, given as for [`variable`], are the same: the same variant and the
    /// same parts. The parts a variant does not carry are ignored.
    #[allow(clippy::too_many_arguments)]
    pub(crate) const fn same_operation(
        append_a: bool,
        value_a: &[u8],
        present_a: bool,
        floor_a: &[u8],
        append_b: bool,
        value_b: &[u8],
        present_b: bool,
        floor_b: &[u8],
    ) -> bool {
        if append_a || append_b {
            return append_a && append_b && bytes_eq(value_a, value_b);
        }
        present_a == present_b
            && (!present_a || bytes_eq(value_a, value_b))
            && bytes_eq(floor_a, floor_b)
    }

    /// Whether two commits carry metadata encodings of which one is a proper prefix of the other: a
    /// value codec that is not prefix-free.
    #[allow(clippy::too_many_arguments)]
    pub(crate) const fn prefix_conflict(
        append_a: bool,
        value_a: &[u8],
        present_a: bool,
        append_b: bool,
        value_b: &[u8],
        present_b: bool,
    ) -> bool {
        !append_a
            && !append_b
            && present_a
            && present_b
            && (is_prefix(value_a, value_b) || is_prefix(value_b, value_a))
    }
}
