# QMDB floor walk, index chains and exclusion proofs, proved in Lean

The claims run production's floor walk `Walk` in
[`storage/src/qmdb/floor/walk.rs`](../../storage/src/qmdb/floor/walk.rs), which `any`'s batches
and `store` drive to advance a batch's inactivity floor; the chain cursor `Cursor` and iterator
`Values` in [`storage/src/index/chain.rs`](../../storage/src/index/chain.rs), which walk the
locations that share one translated key; and an ordered database's exclusion check `excludes` in
[`storage/src/qmdb/current/ordered/exclusion.rs`](../../storage/src/qmdb/current/ordered/exclusion.rs)
with its successor search `next_index` in
[`storage/src/qmdb/current/ordered/successor.rs`](../../storage/src/qmdb/current/ordered/successor.rs).
[`verification/README.md`](../README.md) describes the method.

## What an auditor reads

The files under proof have no dependencies, so this crate compiles them unchanged:

- [`floor/walk.rs`](../../storage/src/qmdb/floor/walk.rs) holds the walk's arithmetic over `u64`
  locations; the callers in `floor.rs` convert to and from `Location`.
- [`index/chain.rs`](../../storage/src/index/chain.rs) is written against the traits
  `IndexEntry`, `OverflowMap` and `Tally`; the hash and tree maps and the metrics implement them
  in `index/storage.rs`.
- [`current/ordered/exclusion.rs`](../../storage/src/qmdb/current/ordered/exclusion.rs) and
  [`current/ordered/successor.rs`](../../storage/src/qmdb/current/ordered/successor.rs) hold
  `excludes` and `next_index`.

Three formal modules state the claims, each with the files below. None has an adversary
(`attacker.rs`), a model (`environment/model.rs`) or a search (`environment/extract.rs`): the
claims compare production with production or with terms stated in `claims/terms.rs`.

- [`floor/formal.rs`](../../storage/src/qmdb/floor/formal.rs) lists the rules a driver of the walk
  follows. Read in full, with [`claims.rs`](../../storage/src/qmdb/floor/formal/claims.rs), its
  input [`claims/inputs.rs`](../../storage/src/qmdb/floor/formal/claims/inputs.rs) and its terms
  [`claims/terms.rs`](../../storage/src/qmdb/floor/formal/claims/terms.rs).
  [`environment/harness.rs`](../../storage/src/qmdb/floor/formal/environment/harness.rs) is the
  driver `drive`, which calls `new`, `reach`, `decide` and `exhaust` as `any`'s batch does;
  it needs little review because the claim holds for every list of active updates and every stop
  point.
- [`index/formal.rs`](../../storage/src/index/formal.rs),
  [`claims.rs`](../../storage/src/index/formal/claims.rs),
  [`claims/inputs.rs`](../../storage/src/index/formal/claims/inputs.rs) and
  [`claims/terms.rs`](../../storage/src/index/formal/claims/terms.rs): read in full.
  [`environment/harness.rs`](../../storage/src/index/formal/environment/harness.rs) holds one
  chain in the maps `Slot` and `Chains` and loops the cursor and iterator over it; it needs
  little review. The claims take the metrics the cursor updates as their environment.
- [`current/ordered/formal.rs`](../../storage/src/qmdb/current/ordered/formal.rs),
  [`claims.rs`](../../storage/src/qmdb/current/ordered/formal/claims.rs),
  [`claims/inputs.rs`](../../storage/src/qmdb/current/ordered/formal/claims/inputs.rs) and
  [`claims/terms.rs`](../../storage/src/qmdb/current/ordered/formal/claims/terms.rs), which
  defines an active key and a linked set of updates: read in full.
  [`environment/harness.rs`](../../storage/src/qmdb/current/ordered/formal/environment/harness.rs)
  runs `excludes` on each update; it needs little review. The claims take keys as `u64`; review
  the argument in `formal.rs` that they carry over to production's keys, because `excludes` and
  `next_index` only compare keys with `==` and `<`.

Each module's `fuzz.rs` (feature `fuzzing`) runs its claims on fuzzed inputs, and on the honest
inputs it builds from them (a walk whose hypotheses hold, a linked database), for the fuzz target
[`qmdb_formal`](../../storage/fuzz/fuzz_targets/qmdb_formal.rs). Each module's `tests.rs` runs
its claims on every small input. [`lean/CommonwareQmdb/Gen/FunsExternal.lean`](lean/CommonwareQmdb/Gen/FunsExternal.lean)
is handwritten and trusted, like the Aeneas library's models: see
[The chain of a translated key](#the-chain-of-a-translated-key).

## What is proved

| Property | Claims | Kind |
| --- | --- | --- |
| The floor a walk reaches lies in `floor..=tip`, at most at the walk's end and at or below every active update it did not decide, no call overflows, and when every active update lies below the end the walk decides exactly the first `Walk::reachable` of them unless a policy stops it | `walk_keeps_floor` | Safety |
| A cursor visits exactly the values `Values` yields, in order, and writes the inline value back | `chain_visits` | Safety |
| A cursor update replaces one value and keeps the rest of the chain | `update_replaces` | Safety |
| A cursor insert past the last value appends and keeps the rest of the chain | `insert_appends` | Safety |
| In a linked database, an update that `excludes` a key proves the key is not active | `exclusion_sound` | Safety |
| In a linked, non-empty database, every inactive key is excluded by exactly one active update | `exclusion_complete` | Safety and liveness |

`walk_keeps_floor` states an invariant of every state a driver reaches, so it is safety.
`exclusion_complete` is both: no two updates disagree on whose span holds an absent key (safety),
and an honest prover always finds an update that proves it absent (liveness).

## The floor walk

`drive` runs `Walk::new`, then `reach` and `decide` over any ascending list of active updates at
or above the floor, stopping where `reach` returns `false` or a policy stops at any index, and
`exhaust` once no active update remains below the end. The walk rewrites each decided update at the
tip or deletes its key, so by `walk_keeps_floor` no active update lies below the new floor, which
replay from the floor, pruning and sync rely on. On a window whose active updates all lie below
the end, as `store::Db::walk` reads them, the walk decides exactly what `Walk::reachable` counts
before it reads them, which the assertions `store::Db::walk` makes on `reach` rely on, given that
`fill_from` reads at most as many candidates as the walk has entries. `Walk.lean`
proves what each method guarantees from any walk state, `WalkFloor.lean` composes those lemmas by
induction over the driver's loop, and `WalkReach.lean` relates the loop to `Walk::reachable`.

## The chain of a translated key

The index keys QMDB's snapshot on lossy translated keys, so different keys can share one chain of
locations: the inline value in the map and the overflow values. The claims range over every chain,
so over every way an adversary makes keys collide, and over every number of steps a caller takes
before it updates or inserts, and over every metrics (`Tally + Copy`) the cursor updates whose
methods return, production's `Metrics` included. They compare production's cursor with
production's iterator, so no model of the chain is needed. So whatever keys collide, `Values` yields every location of the
chain (`chain_visits`), and whichever value a caller updates (`update_replaces`) or appends
(`insert_appends`), the rest of the chain is kept.

Two adjustments work around the tools. Aeneas's model of `Vec::insert` rejects inserting at the
end, which Rust allows, so `chain.rs`'s `insert_at` pushes there. And
`lean/CommonwareQmdb/Gen/FunsExternal.lean` is handwritten, defining `Vec::remove` and `Vec::pop`,
which the Aeneas library does not model; that file is trusted.

## Exclusion proofs of an ordered database

`ExclusionProof::verify` accepts an update for a key only if `excludes` holds: the key differs
from the update's key and lies in the cyclic span up to its next key. Link repair
(`any::batch::repair_links`) writes each update's next key with `next_index`, which
`Exclusion.lean` proves returns the cyclic successor among sorted keys. `claims::terms::linked`
says the active keys are strictly ascending and each update's next key is the one
`next_index` picks after its own; it is a hypothesis of both exclusion claims. With the Merkle
binding claims of [`verification/merkle`](../merkle/README.md), `exclusion_sound` means that a
verified exclusion proof implies absence.

## What is not proved

| Gap | Why |
| --- | --- |
| That the loops in `any::batch` and `store::Db::walk` drive the walk by the rules in `floor/formal.rs`, and that `any`'s batch, which reads the active updates in rounds, matches `drive` | They are async and not extracted. The fuzz targets `qmdb_any_unordered_operations` and `qmdb_any_ordered_operations` check every commit's floor and the walk's decisions against `storage/fuzz/src/floor.rs`; breaking `Walk::decide` makes them fail. |
| That `active` is the set of active updates (the activity bitmap and index), and replay from the floor itself | Storage code outside the walk, not extracted; `walk_keeps_floor` takes the active updates as an argument. |
| The hash and tree maps behind `OverflowMap` and `IndexEntry` (`storage.rs`, `unordered.rs`, `ordered.rs`), and the map lookup of a translated key | The claims run the chain on the harness's maps. |
| Which value production's index callers update: that `any::Db::get_with_loc`, `index_build::find_update_op` and `index_build::update_at_cursor` step to the location whose key matches, and that the snapshot holds one location per active key | The callers choose by reading each location's key from the log, asynchronously. |
| Chains too long to exist in memory | `terms::too_long` excludes them, so the claims' lists stay representable. |
| That link repair calls `next_index` on exactly the active keys, and so keeps the updates linked | The async batch code is not extracted; `linked` is a hypothesis of the exclusion claims. The ordered fuzz target checks it. |

## Running it

```sh
verification/qmdb/check.sh   # fuzzing, reproducible extraction, Lean proofs
```

Before `prove.sh`, `check.sh` runs the fuzz targets `qmdb_any_unordered_operations`,
`qmdb_any_ordered_operations` and `qmdb_formal` for `FUZZ_SECONDS` each (default 60). `FAST=1
verification/qmdb/check.sh CommonwareQmdb.Walk` skips the fuzzing and builds only the named Lean
targets.
