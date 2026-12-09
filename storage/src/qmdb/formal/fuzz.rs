//! Runs the claims of `super` on production's keyless operations, for the fuzz targets. `Claim`
//! and `check` run any claim on production's nodes; `Parts` converts production's operations
//! into the claims' inputs, and `keyless_proof_claims` builds the binding claims of a proof;
//! `encodes_variable` and `encodes_fixed` check that production writes the bytes the claims
//! render. This glue is not extracted or proved.

use super::{
    attacker,
    claims::{
        self,
        inputs::{self, Parts},
    },
    environment::harness::{fixed, variable},
};
use crate::{
    merkle::{Family, Location, Proof, proof::FamilyNodes},
    qmdb::{
        self,
        keyless::Operation,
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

impl<F: Family, V: VariableValue> From<&Operation<F, VariableEncoding<V>>> for Parts {
    fn from(op: &Operation<F, VariableEncoding<V>>) -> Self {
        match op {
            Operation::Append(value) => Self {
                append: true,
                value: value.encode().to_vec(),
                present: false,
                floor: Vec::new(),
            },
            Operation::Commit(metadata, floor) => Self {
                append: false,
                value: metadata
                    .as_ref()
                    .map_or_else(Vec::new, |m| m.encode().to_vec()),
                present: metadata.is_some(),
                floor: floor.encode().to_vec(),
            },
        }
    }
}

impl<F: Family, V: FixedValue> From<&Operation<F, FixedEncoding<V>>> for Parts {
    fn from(op: &Operation<F, FixedEncoding<V>>) -> Self {
        match op {
            Operation::Append(value) => Self {
                append: true,
                value: value.encode().to_vec(),
                present: false,
                floor: vec![0; 8],
            },
            Operation::Commit(metadata, floor) => Self {
                append: false,
                value: metadata
                    .as_ref()
                    .map_or_else(|| vec![0; V::SIZE], |m| m.encode().to_vec()),
                present: metadata.is_some(),
                floor: floor.as_u64().to_be_bytes().to_vec(),
            },
        }
    }
}

/// Whether production writes `op` as `variable` renders its parts.
pub fn encodes_variable<F: Family, V: VariableValue>(
    op: &Operation<F, VariableEncoding<V>>,
) -> bool {
    let parts = Parts::from(op);
    op.encode()[..] == variable(parts.append, &parts.value, parts.present, &parts.floor)[..]
}

/// Whether production writes `op` as `fixed` renders its parts.
pub fn encodes_fixed<F: Family, V: FixedValue>(op: &Operation<F, FixedEncoding<V>>) -> bool {
    let parts = Parts::from(op);
    op.encode()[..]
        == fixed(
            parts.append,
            &parts.value,
            parts.present,
            V::SIZE,
            &parts.floor,
        )[..]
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
    let operation = |op| attacker::OperationProof {
        parts: Parts::from(op),
        proof: proof.into(),
    };
    let mut claims = vec![Claim::ValueBinding(inputs::ValueBinding {
        location: *location,
        a: operation(op),
        b: operation(other),
    })];
    let (a, b) = (Parts::from(op), Parts::from(other));
    if !a.append && !b.append {
        let commit = |parts: Parts| attacker::CommitProof {
            location: *location,
            metadata: parts.value,
            present: parts.present,
            floor: parts.floor,
            proof: proof.into(),
        };
        claims.push(Claim::CommitBinding(inputs::CommitBinding {
            a: commit(a),
            b: commit(b),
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
        a: a.into(),
        b: b.into(),
    })
}

/// The claim that `a` and `b` have different fixed encodings, `claims::fixed_injective`.
pub fn fixed_injective_claim<F: Family, V: FixedValue, D>(
    a: &Operation<F, FixedEncoding<V>>,
    b: &Operation<F, FixedEncoding<V>>,
) -> Claim<D> {
    Claim::FixedInjective(inputs::FixedInjective {
        value_size: V::SIZE,
        a: a.into(),
        b: b.into(),
    })
}
