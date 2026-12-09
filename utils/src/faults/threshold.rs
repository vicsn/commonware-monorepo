//! Arithmetic shared by fault models and the quorum proof.

pub const fn max_faults_3f1(n: u32) -> u32 {
    (n - 1) / 3
}

pub const fn quorum_size(n: u32, max_faults: u32) -> u32 {
    n - max_faults
}
