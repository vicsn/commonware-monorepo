# Simplex verification

The [Rust claims and extraction entry point](../../consensus/src/simplex/formal) describe the protocol evidence, environmental assumptions and properties. The extraction crate compiles the decision functions from their production source files. Charon and Aeneas translate the Rust claim bodies and their dependencies into [Lean](lean/CommonwareSimplex/Gen). The proof modules establish that each claim returns `ok true` for every input, including inputs outside the environmental assumptions, where conditional claims return true by implication.

Run `verification/simplex/check.sh` from the repository root. It runs the Rust tests, regenerates and compares the extraction, and builds the Lean library. Install the Lean version in [lean-toolchain](lean/lean-toolchain) and the Charon and Aeneas versions listed in [extract.sh](../extract.sh). An installation outside the hax cache can set `CHARON` and `AENEAS` to the respective executable paths.

The [claim checker](../lean/CommonwareVerification/Check.lean) compares each theorem's type against the extracted function and audits its axioms. Cryptographic authentication, journal storage and message delivery enter the claims through explicit evidence. The scope of each proof depends on which production decisions consume that evidence.
