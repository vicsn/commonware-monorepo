//! Builds production's tables for the claims.

use super::super::engine::field::{
    Exp, GF_ORDER, GfElement, Log, Mul16Entry, fill_exp_log, fill_mul16_entry,
};

/// Production's [`Exp`] and [`Log`] tables, on the heap as production keeps them.
pub struct Tables {
    /// Exponentiation table.
    pub exp: Box<Exp>,
    /// Logarithm table.
    pub log: Box<Log>,
}

/// Runs production's table generation.
pub fn tables() -> Tables {
    let mut exp = Box::new([0; GF_ORDER]);
    let mut log = Box::new([0; GF_ORDER]);
    fill_exp_log(&mut exp, &mut log);
    Tables { exp, log }
}

/// Runs production's generation of the `Scalar` engine's lookups for the multiplier with
/// logarithm `log_m`.
pub fn mul16_entry(log_m: GfElement, tables: &Tables) -> Mul16Entry {
    let mut lut = [[0; 16]; 4];
    fill_mul16_entry(&mut lut, log_m, &tables.exp, &tables.log);
    lut
}
