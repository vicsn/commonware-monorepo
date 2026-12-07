# QMDB floor walk, index chains and exclusion proofs, proved in Lean

Production advances a batch's inactivity floor with `Walk` in
[`storage/src/qmdb/floor/walk.rs`](../../storage/src/qmdb/floor/walk.rs): `any`'s batches and
`store` construct it, reach each active update, decide it and exhaust the window. This crate proves,
in Lean, what each of those methods guarantees, from which the floor a walk reaches never passes an
active update it did not decide, for every driver that follows the rules in `floor/formal.rs`. It follows
[`verification/merkle`](../merkle/README.md): the claim is a Rust function that returns `true`,
Aeneas extracts it, and Lean proves it returns `true` on every input.

## Kind of claim

Each claim below is labelled with the kind of property it states about production's behaviour.
Every Lean theorem says that the claim function returns `true`, so the claim function itself
terminates; the label ignores that and looks at what the claim says. A *safety* claim says that
something bad never happens: a wrong value, a wrong acceptance or a violated postcondition. A
*liveness* claim promises that something good does happen: a call completes successfully or a
state is reachable. `exclusion_complete` is both: no update disagrees on whose span holds an
absent key (safety), and an honest prover always finds an update that proves it absent
(liveness). The floor-walk claim states an invariant of every state a driver reaches, so it is
safety.

## What an auditor reads

Only Rust:

- [`floor/walk.rs`](../../storage/src/qmdb/floor/walk.rs): the code under proof, moved out of
  `floor.rs` unchanged in behaviour so it has no dependencies. It works on `u64` locations; the
  callers convert to and from `Location`.
- [`floor/formal.rs`](../../storage/src/qmdb/floor/formal.rs): the rules a driver of the walk
  follows, the driver [`formal/harness.rs`](../../storage/src/qmdb/floor/formal/harness.rs)
  (`drive`, which calls `new`, `reach`, `decide` and `exhaust` as `any`'s batch does, over any
  ascending list of active updates and any stop point), and the claim in
  [`formal/claims.rs`](../../storage/src/qmdb/floor/formal/claims.rs).

- **`walk_keeps_floor` (safety):** the driver `drive` runs `Walk::new`, then `reach` and `decide`
  over any ascending list of active updates at or above the floor, stopping where `reach` returns
  `false` or a policy stops at any index, and `exhaust` once no active update remains below the end.
  Whatever the limits, the floor ends in `floor..=tip`, at most at the walk's end, and at or below
  every active update the walk did not decide, and no call overflows. The walk rewrites each
  decided update at the tip or deletes its key, so no active update lies below the new floor,
  which replay from the floor, pruning and sync rely on. The proof is an induction over the driver's
  loop, using lemmas about each method (`walk_new_spec`, `walk_reach_spec`, `walk_decide_spec`,
  `walk_exhaust_spec` in `Walk.lean`). `any`'s batch reads the active updates in rounds and `drive`
  visits them in the same order; that the batch matches `drive` is not proved.

[`lean/CommonwareQmdb.lean`](lean/CommonwareQmdb.lean) runs `#check_claims`, the generic command of
[`verification/lean`](../lean) (a Lake path dependency shared by every target), which fails unless every extracted function of
`formal::claims` has a theorem stating exactly that, using only `propext`, `Classical.choice` and
`Quot.sound`. The rest of the Lean is checked proof. The trusted base is that of every
target: Charon, Aeneas and its library, Lean, and `Check.lean` and `Prelude.lean` of `verification/lean`.

## The chain of a translated key

The index keys QMDB's snapshot on lossy translated keys, so different keys can share one chain of
locations: the inline value in the map and the overflow values. Production walks it with `Cursor` and
`Values` in [`index/chain.rs`](../../storage/src/index/chain.rs), moved out of `index/storage.rs`
behind the traits `IndexEntry`, `OverflowMap` and `Tally` so that it has no dependencies; the hash
and tree maps and the metrics implement them in `storage.rs`. [`index/formal/harness.rs`](../../storage/src/index/formal/harness.rs)
runs the cursor and iterator on one chain held by simple maps, and
[`formal/claims.rs`](../../storage/src/index/formal/claims.rs) states, for every chain:

- **`chain_visits` (safety):** the cursor visits exactly the values `Values` yields, in the same order and
  starting with the inline value, and writes the inline value back.

The claims compare production's cursor with production's iterator, so no model of the chain is
needed.
- **`update_replaces` (safety):** a cursor that steps to the `steps`-th value, for any `steps`, and updates it
  leaves the same chain with that value replaced, as `Values` yields it.
- **`insert_appends` (safety):** a cursor that steps past the last value and inserts leaves the same chain with
  the new value appended.

So whatever keys collide, `Values` yields every location of the chain, and whichever value a caller
updates, or that it appends, the rest of the chain is kept. Which value production's callers update
(`any::Db::get_with_loc`, `index_build::find_update_op` and `update_at_cursor`, which read each
location's key from the log) is not proved. The claims exclude chains too long to exist in memory.

Two adjustments work around the tools: Aeneas's model of `Vec::insert` rejects inserting at the end,
which Rust allows, so `insert_at` pushes there; and `lean/CommonwareQmdb/Gen/FunsExternal.lean` is
handwritten, defining `Vec::remove` and `Vec::pop`, which the Aeneas library does not model. That
file is trusted, like the library's models.

## Exclusion proofs of an ordered database

`ExclusionProof::verify` accepts an update for a key only if production's `excludes`
([`current/ordered/exclusion.rs`](../../storage/src/qmdb/current/ordered/exclusion.rs), moved out of
the inline `contains_cyclic` check) holds: the key differs from the update's key and lies in the
cyclic span up to its next key. Link repair (`any::batch::repair_links`) writes each update's next
key with production's binary search `next_index`
([`current/ordered/successor.rs`](../../storage/src/qmdb/current/ordered/successor.rs), moved out of
`any/ordered/mod.rs`), which Lean proves returns the cyclic successor among sorted keys.
`claims::terms::linked` says the active keys, byte strings, are strictly ascending and each update's
next key is the one `next_index` picks after its own, and
[`formal/claims.rs`](../../storage/src/qmdb/current/ordered/formal/claims.rs):

- **`exclusion_sound` (safety):** in a linked database, an active update that `excludes` a key proves the key
  is not active. With the Merkle binding claims, a verified exclusion proof means absence.
- **`exclusion_complete` (safety and liveness):** in a linked, non-empty database, every inactive key is excluded by exactly
  one active update.

That the async batch code calls `next_index` on exactly the active keys, and so keeps the updates
linked, is not proved; it is a hypothesis of both claims.

## Not covered

- That the async loops in `any::batch` and `store::Db::walk` drive the walk by the rules in
  `floor/formal.rs`; they are not extracted. The fuzz targets `qmdb_any_unordered_operations` and
  `qmdb_any_ordered_operations` check every commit's floor and the walk's decisions against
  `storage/fuzz/src/floor.rs`; breaking `Walk::decide` makes them fail.
- That `active` really is the set of active updates (the activity bitmap and index), and replay from
  the floor itself.
- The hash and tree maps behind `OverflowMap` and `IndexEntry` (`storage.rs`, `unordered.rs`,
  `ordered.rs`), the map lookup of a translated key, and the async reads of each location's key.
- That production's index callers step to the location whose key matches before they update, and
  that the snapshot holds one location per active key.
- Unit tests in `floor.rs`, `index/formal.rs` and `ordered/formal.rs` run the claims on every small input.

## Running

Pins as `verification/merkle`.

```sh
verification/qmdb/check.sh   # fuzzing, reproducible extraction, Lean proofs
```

`verification/extract.sh qmdb` regenerates `lean/CommonwareQmdb/Gen` after a change to the files
under proof or under `formal/`; commit the result. `FAST=1 verification/qmdb/check.sh
CommonwareQmdb.Walk` skips the fuzzing and builds only the named Lean targets.
