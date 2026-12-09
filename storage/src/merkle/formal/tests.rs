//! Tests that run the claims of [`super`] on production's MMR and MMB, through [`super::fuzz`].

use super::fuzz::{check, multi_completeness_applies, multi_completeness_claim};
use crate::merkle::{Bagging::ForwardFold, Family, hasher::Standard, mmb, mmr};
use commonware_cryptography::Sha256;

fn multi_completeness_holds<F: Family>() {
    let hasher = Standard::<Sha256>::new(ForwardFold);
    for leaves in 1..70u8 {
        let elements: Vec<Vec<u8>> = (0..leaves).map(|i| vec![i, i ^ 0x5a]).collect();
        assert!(multi_completeness_applies::<F, _>(&hasher, &elements));
        let n = u64::from(leaves);
        for locations in [vec![0], vec![n - 1], vec![0, n - 1], (0..n).collect()] {
            let claim = multi_completeness_claim(&elements, &locations);
            assert!(check::<F, _>(&hasher, &claim));
        }
    }
}

#[test]
fn multi_completeness_holds_on_mmr() {
    multi_completeness_holds::<mmr::Family>();
}

#[test]
fn multi_completeness_holds_on_mmb() {
    multi_completeness_holds::<mmb::Family>();
}
