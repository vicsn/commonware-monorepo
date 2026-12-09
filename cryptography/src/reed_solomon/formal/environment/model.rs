//! Shards of one field element each, on which production's schedules run as they do on chunks,
//! and the textbook definitions the claims compare production with:
//!
//! - [`reference`](mod@reference): multiplication of polynomials over GF(2) modulo `GF_POLYNOMIAL`, the change
//!   from Cantor-basis coordinates to polynomial coefficients, the polynomials vanishing on the
//!   spans of the first basis elements, and what makes a list of values a codeword. An auditor
//!   reads all of it.
//! - [`elements`]: shards of one field element each, on which the schedules of
//!   `engine/transform.rs` run as they do on production's chunks.
//! - [`rate`]: the same shards as the work buffer of the encoding and decoding schedules of
//!   `rate/schedule.rs`.

#[path = "model/elements.rs"]
pub(crate) mod elements;
#[path = "model/rate.rs"]
pub(crate) mod rate;
#[path = "model/reference.rs"]
pub(crate) mod reference;
