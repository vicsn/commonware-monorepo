//! Runs the claims of `super` on production's keyless operations, for the fuzz targets. `Claim`
//! and `check` run any claim on production's nodes; `variable_parts` and `fixed_parts` convert
//! production's operations into the claims' inputs, and `keyless_proof_claims` builds the binding
//! claims of a proof; `encodes_variable` and `encodes_fixed` check that production writes the
//! bytes the claims render. This glue is not extracted or proved.

use super::{
    attacker,
    claims::{self, inputs},
    environment::harness::{fixed, variable},
};
use crate::{
    merkle::{Family, Location, Proof, proof::FamilyNodes},
    qmdb::{
        self,
        keyless::Operation,
        operation::frame::Keyless,
        value::{FixedEncoding, FixedValue, VariableEncoding, VariableValue},
    },
};
use alloc::{vec, vec::Vec};
use commonware_codec::Encode as _;
use commonware_cryptography::Hasher;

/// A claim of `super::claims` with its input, for digests `D`.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub enum Claim<D> {
    /// `claims::variable_injective`.
    VariableInjective(inputs::VariableInjective),
    /// `claims::fixed_injective`.
    FixedInjective(inputs::FixedInjective),
    /// `claims::value_binding`.
    ValueBinding(inputs::ValueBinding<D>),
    /// `claims::commit_binding`.
    CommitBinding(inputs::CommitBinding<D>),
}

/// Whether `claim` holds, the binding claims on production's nodes of family `F` under the
/// database hasher of `H`. Lean proves every claim true: with SHA-256, a binding claim that fails
/// would show a hash collision.
pub fn check<F: Family, H: Hasher>(claim: &Claim<H::Digest>) -> bool {
    let hasher = qmdb::hasher::<H>();
    let nodes = FamilyNodes::<F, _>::new(&hasher);
    match claim {
        Claim::VariableInjective(input) => claims::variable_injective(input),
        Claim::FixedInjective(input) => claims::fixed_injective(input),
        Claim::ValueBinding(input) => claims::value_binding(&nodes, input),
        Claim::CommitBinding(input) => claims::commit_binding(&nodes, input),
    }
}

/// `op` by the variable encodings of its parts.
fn variable_parts<F: Family, V: VariableValue>(
    op: &Operation<F, VariableEncoding<V>>,
) -> inputs::Operation {
    match op {
        Operation::Append(value) => Keyless::Append(value.encode().to_vec()),
        Operation::Commit(metadata, floor) => Keyless::Commit(
            metadata.as_ref().map(|m| m.encode().to_vec()),
            floor.encode().to_vec(),
        ),
    }
}

/// `op` by the fixed encodings of its parts.
fn fixed_parts<F: Family, V: FixedValue>(op: &Operation<F, FixedEncoding<V>>) -> inputs::Operation {
    match op {
        Operation::Append(value) => Keyless::Append(value.encode().to_vec()),
        Operation::Commit(metadata, floor) => Keyless::Commit(
            metadata.as_ref().map(|m| m.encode().to_vec()),
            floor.as_u64().to_be_bytes().to_vec(),
        ),
    }
}

/// Whether production writes `op` as `variable` renders its parts.
pub fn encodes_variable<F: Family, V: VariableValue>(
    op: &Operation<F, VariableEncoding<V>>,
) -> bool {
    op.encode()[..] == variable(&variable_parts(op))[..]
}

/// Whether production writes `op` as `fixed` renders its parts.
pub fn encodes_fixed<F: Family, V: FixedValue>(op: &Operation<F, FixedEncoding<V>>) -> bool {
    op.encode()[..] == fixed(&fixed_parts(op), V::SIZE)[..]
}

/// The binding claims on `proof`, a single-operation proof of `op` at `location` from a keyless
/// database, against `other`, an operation the adversary claims at `location` with the same
/// proof: `claims::value_binding`, and `claims::commit_binding` when both are commits.
pub fn keyless_proof_claims<F: Family, D: commonware_cryptography::Digest, V: VariableValue>(
    location: Location<F>,
    op: &Operation<F, VariableEncoding<V>>,
    proof: &Proof<F, D>,
    other: &Operation<F, VariableEncoding<V>>,
) -> Vec<Claim<D>> {
    let mut claims = vec![Claim::ValueBinding(inputs::ValueBinding {
        location: *location,
        a: attacker::OperationProof {
            operation: variable_parts(op),
            proof: proof.into(),
        },
        b: attacker::OperationProof {
            operation: variable_parts(other),
            proof: proof.into(),
        },
    })];
    if matches!((op, other), (Operation::Commit(..), Operation::Commit(..))) {
        let commit = |op| attacker::LocatedProof {
            location: *location,
            operation: variable_parts(op),
            proof: proof.into(),
        };
        claims.push(Claim::CommitBinding(inputs::CommitBinding {
            a: commit(op),
            b: commit(other),
        }));
    }
    claims
}

/// The claim that `a` and `b` have different variable encodings, `claims::variable_injective`.
pub fn variable_injective_claim<F: Family, V: VariableValue, D>(
    a: &Operation<F, VariableEncoding<V>>,
    b: &Operation<F, VariableEncoding<V>>,
) -> Claim<D> {
    Claim::VariableInjective(inputs::VariableInjective {
        a: variable_parts(a),
        b: variable_parts(b),
    })
}

/// The claim that `a` and `b` have different fixed encodings, `claims::fixed_injective`.
pub fn fixed_injective_claim<F: Family, V: FixedValue, D>(
    a: &Operation<F, FixedEncoding<V>>,
    b: &Operation<F, FixedEncoding<V>>,
) -> Claim<D> {
    Claim::FixedInjective(inputs::FixedInjective {
        value_size: V::SIZE,
        a: fixed_parts(a),
        b: fixed_parts(b),
    })
}
