//! What the claims quantify over.

/// A buffer length and the two ends of a range.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Bounds {
    pub len: usize,
    pub start: usize,
    pub end: usize,
}

/// A buffer length.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Len {
    pub len: usize,
}
