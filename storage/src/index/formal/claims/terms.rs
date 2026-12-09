//! The terms the claims are stated in. Lean checks every function of [`super`] as a claim, so
//! these live in a module of their own.

/// Whether two lists of values are equal.
pub(crate) const fn same_values(a: &[u64], b: &[u64]) -> bool {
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

/// Whether a chain of `chain.len()` overflow values, with its inline value and one more value,
/// could not be held in a vector. Such a chain cannot exist in memory; excluding it keeps the
/// claims' lists representable.
pub(crate) const fn too_long(chain: &[u64]) -> bool {
    chain.len() > usize::MAX - 2
}
