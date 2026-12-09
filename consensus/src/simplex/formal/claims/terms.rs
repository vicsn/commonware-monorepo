//! Vote statements for one fixed epoch and view.
//!
//! IDs identify full proposals, including their parent views and payloads.

#[derive(Clone, Copy)]
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub enum Statement {
    Notarize(u64),
    Finalize(u64),
    Nullify,
}

pub const fn incompatible(left: Statement, right: Statement) -> bool {
    match (left, right) {
        (Statement::Notarize(a), Statement::Notarize(b))
        | (Statement::Finalize(a), Statement::Finalize(b)) => a != b,
        (Statement::Finalize(_), Statement::Nullify)
        | (Statement::Nullify, Statement::Finalize(_)) => true,
        _ => false,
    }
}
