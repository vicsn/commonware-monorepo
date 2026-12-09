//! Renders keyless operations through production's `operation/frame.rs`, from the encodings of
//! their parts, for the claims in [`super::super::claims`]. Nothing is assumed about the codecs
//! of the parts, so this needs little review.

use crate::qmdb::operation::frame::{self, Part, Sink};
use alloc::vec::Vec;

/// A sink that collects the bytes written to it.
pub(crate) struct ByteSink {
    /// The bytes written so far.
    pub(crate) bytes: Vec<u8>,
}

impl Sink for ByteSink {
    fn put_u8(&mut self, byte: u8) {
        self.bytes.push(byte);
    }

    fn put_zeros(&mut self, count: usize) {
        let mut i = 0;
        while i < count {
            self.bytes.push(0);
            i += 1;
        }
    }
}

/// A part given by its encoding.
pub(crate) struct Raw<'a>(pub(crate) &'a [u8]);

impl Part<ByteSink> for Raw<'_> {
    fn write_to(&self, sink: &mut ByteSink) {
        push_all(&mut sink.bytes, self.0);
    }
}

/// Appends `part` to `bytes`.
fn push_all(bytes: &mut Vec<u8>, part: &[u8]) {
    let mut i = 0;
    while i < part.len() {
        bytes.push(part[i]);
        i += 1;
    }
}

/// The variable encoding of a keyless operation, from the encodings of its parts. `append`
/// selects the variant. An append carries `value`. A commit carries `value` as its metadata if
/// `present`, and the floor encoded as `floor`.
pub(crate) fn variable(append: bool, value: &[u8], present: bool, floor: &[u8]) -> Vec<u8> {
    let mut sink = ByteSink { bytes: Vec::new() };
    if append {
        frame::append_variable(&mut sink, &Raw(value));
    } else if present {
        frame::commit_variable(&mut sink, Some(&Raw(value)), &Raw(floor));
    } else {
        frame::commit_variable::<ByteSink, Raw<'_>, Raw<'_>>(&mut sink, None, &Raw(floor));
    }
    sink.bytes
}

/// The fixed encoding of a keyless operation, as [`variable`], for values of `value_size` bytes.
pub(crate) fn fixed(
    append: bool,
    value: &[u8],
    present: bool,
    value_size: usize,
    floor: &[u8],
) -> Vec<u8> {
    let mut sink = ByteSink { bytes: Vec::new() };
    if append {
        frame::append_fixed(&mut sink, &Raw(value));
    } else if present {
        frame::commit_fixed(&mut sink, Some(&Raw(value)), value_size, &Raw(floor));
    } else {
        frame::commit_fixed::<ByteSink, Raw<'_>, Raw<'_>>(&mut sink, None, value_size, &Raw(floor));
    }
    sink.bytes
}
