//! The framing of an encoded QMDB operation: its tag, and how its parts follow the tag.
//!
//! Each part (a value, a floor) is written by its own codec through [`Part`], and the bytes go to
//! a [`Sink`]. The file depends on nothing else in the crate, so that `verification/merkle` can
//! compile it unchanged and extract it to Lean with Aeneas.

/// Tag of a commit operation. Every database tags its commits alike.
pub(crate) const COMMIT: u8 = 0;
/// Tag of an update operation of an `any` or `current` database.
pub(crate) const UPDATE: u8 = 1;
/// Tag of a delete operation of an `any` or `current` database.
pub(crate) const DELETE: u8 = 2;
/// Tag of a set operation of an `immutable` database.
pub(crate) const SET: u8 = 3;
/// Tag of an append operation of a `keyless` database.
pub(crate) const APPEND: u8 = 4;

// The first byte of an encoded operation names its variant, so the tags must differ.
const _: () = {
    let tags = [COMMIT, UPDATE, DELETE, SET, APPEND];
    let mut i = 0;
    while i < tags.len() {
        let mut j = i + 1;
        while j < tags.len() {
            assert!(tags[i] != tags[j]);
            j += 1;
        }
        i += 1;
    }
};

/// Encoded size of a floor in the fixed encoding.
pub(crate) const FIXED_FLOOR_SIZE: usize = 8;

/// Where the bytes of an operation go.
pub(crate) trait Sink {
    /// Writes one byte.
    fn put_u8(&mut self, byte: u8);

    /// Writes `count` zero bytes.
    fn put_zeros(&mut self, count: usize);
}

/// A part of an operation that its own codec writes.
pub(crate) trait Part<S: Sink> {
    /// Writes the part's encoding.
    fn write_to(&self, sink: &mut S);
}

/// A keyless operation, over the types of its parts: `V` for a value and `L` for a floor.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub enum Keyless<V, L> {
    /// An append of a value.
    Append(V),
    /// A commit with optional metadata and a floor.
    Commit(Option<V>, L),
}

/// Writes optional metadata: a byte that says if it is present, then its encoding.
fn metadata<S: Sink, V: Part<S>>(sink: &mut S, metadata: Option<&V>) {
    match metadata {
        Some(value) => {
            sink.put_u8(1);
            value.write_to(sink);
        }
        None => sink.put_u8(0),
    }
}

/// Writes the payload of a commit in the variable encoding: its optional metadata, then its
/// floor.
pub(crate) fn commit_payload_variable<S: Sink, V: Part<S>, L: Part<S>>(
    sink: &mut S,
    metadata_value: Option<&V>,
    floor: &L,
) {
    metadata(sink, metadata_value);
    floor.write_to(sink);
}

/// Writes the payload of a commit in the fixed encoding: its optional metadata, as zeros when
/// absent, then its floor of [`FIXED_FLOOR_SIZE`] bytes. Values have `value_size` bytes.
pub(crate) fn commit_payload_fixed<S: Sink, V: Part<S>, L: Part<S>>(
    sink: &mut S,
    metadata_value: Option<&V>,
    value_size: usize,
    floor: &L,
) {
    match metadata_value {
        Some(value) => {
            sink.put_u8(1);
            value.write_to(sink);
        }
        None => {
            sink.put_u8(0);
            sink.put_zeros(value_size);
        }
    }
    floor.write_to(sink);
}

/// Writes a keyless append in the variable encoding.
pub(crate) fn append_variable<S: Sink, V: Part<S>>(sink: &mut S, value: &V) {
    sink.put_u8(APPEND);
    value.write_to(sink);
}

/// Writes a keyless append in the fixed encoding, padded to the size of a commit.
pub(crate) fn append_fixed<S: Sink, V: Part<S>>(sink: &mut S, value: &V) {
    sink.put_u8(APPEND);
    value.write_to(sink);
    sink.put_zeros(1 + FIXED_FLOOR_SIZE);
}

/// Writes a keyless commit in the variable encoding.
pub(crate) fn commit_variable<S: Sink, V: Part<S>, L: Part<S>>(
    sink: &mut S,
    metadata_value: Option<&V>,
    floor: &L,
) {
    sink.put_u8(COMMIT);
    commit_payload_variable(sink, metadata_value, floor);
}

/// Writes a keyless commit in the fixed encoding.
pub(crate) fn commit_fixed<S: Sink, V: Part<S>, L: Part<S>>(
    sink: &mut S,
    metadata_value: Option<&V>,
    value_size: usize,
    floor: &L,
) {
    sink.put_u8(COMMIT);
    commit_payload_fixed(sink, metadata_value, value_size, floor);
}

/// Writes a keyless operation in the variable encoding.
pub(crate) fn keyless_variable<S: Sink, V: Part<S>, L: Part<S>>(sink: &mut S, op: &Keyless<V, L>) {
    match op {
        Keyless::Append(value) => append_variable(sink, value),
        Keyless::Commit(None, floor) => commit_variable::<S, V, L>(sink, None, floor),
        Keyless::Commit(Some(metadata_value), floor) => {
            commit_variable(sink, Some(metadata_value), floor)
        }
    }
}

/// Writes a keyless operation in the fixed encoding. Values have `value_size` bytes.
pub(crate) fn keyless_fixed<S: Sink, V: Part<S>, L: Part<S>>(
    sink: &mut S,
    op: &Keyless<V, L>,
    value_size: usize,
) {
    match op {
        Keyless::Append(value) => append_fixed(sink, value),
        Keyless::Commit(None, floor) => commit_fixed::<S, V, L>(sink, None, value_size, floor),
        Keyless::Commit(Some(metadata_value), floor) => {
            commit_fixed(sink, Some(metadata_value), value_size, floor)
        }
    }
}
