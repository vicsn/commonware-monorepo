//! Renders keyless operations through production's `operation/frame.rs`, from the encodings of
//! their parts, for the claims in [`super::super::claims`]. Nothing is assumed about the codecs
//! of the parts, so this needs little review.

use super::super::claims::inputs::Operation;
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
impl Part<ByteSink> for Vec<u8> {
    fn write_to(&self, sink: &mut ByteSink) {
        push_all(&mut sink.bytes, self);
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

/// The variable encoding of `op`, as production's `frame::keyless_variable` writes it.
pub(crate) fn variable(op: &Operation) -> Vec<u8> {
    let mut sink = ByteSink { bytes: Vec::new() };
    frame::keyless_variable(&mut sink, op);
    sink.bytes
}

/// The fixed encoding of `op`, as production's `frame::keyless_fixed` writes it for values of
/// `value_size` bytes.
pub(crate) fn fixed(op: &Operation, value_size: usize) -> Vec<u8> {
    let mut sink = ByteSink { bytes: Vec::new() };
    frame::keyless_fixed(&mut sink, op, value_size);
    sink.bytes
}
