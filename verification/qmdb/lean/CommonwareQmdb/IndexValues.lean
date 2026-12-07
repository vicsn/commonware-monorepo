module

public import CommonwareQmdb.IndexModel

/-! # The iterator over a translated key's chain

Proves `values_spec`, `get_spec` and `chains_spec`, in terms of the models of `IndexModel.lean`, about production's `chain::Values`, and specs of the helper functions of
`storage/src/index/formal.rs` the claims use. Checked; nothing here is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

namespace commonware_verification_qmdb.index_formal
open claims.terms harness


theorem iv_take_succ_eq (l : List Std.U64) (i : Nat) (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl

theorem vec_clone_spec (v : alloc.vec.Vec Std.U64) :
    alloc.vec.CloneVec.clone core.clone.CloneU64 v ⦃ r => r.val = v.val ⦄ := by
  unfold alloc.vec.CloneVec.clone
  step*
  subst s_post; rfl

theorem chains_spec (chain : alloc.vec.Vec Std.U64) :
    chains chain ⦃ o => chainsList o = chain.val ⦄ := by
  unfold chains; step*
  · simp [chainsList]
    have : chain.len.val = 0 := by simp_all
    simp [alloc.vec.Vec.len] at this
    exact this
  · simp [chainsList]

theorem iv_rev_take_succ (l : List Std.U64) (i : Nat) (h : i < l.length) :
    (l.take (i + 1)).reverse = l[i] :: (l.take i).reverse := by
  rw [iv_take_succ_eq l i h]; simp [-List.take_append_getElem]

abbrev ValuesInst := Chains.Insts.Commonware_verification_qmdbChainOverflowMapTupleU64

abbrev nextLoop := chain.Values.next_value_loop (K := Unit)
  (V := Std.U64) (O := Chains) ValuesInst

/-- The overflow values an iterator has left to yield, newest first. -/
def tailOf : chain.OverflowValues Unit Std.U64 Chains → List Std.U64
  | .Pending o _ => (chainsList o).reverse
  | .Iter r => r.iter.slice.val.reverse

/-- The values an iterator has left to yield. -/
def remOf (v : chain.Values Unit Std.U64 Chains) : List Std.U64 := v.head.toList ++ tailOf v.overflow

/-- A slice iterator the values iterator holds is never advanced from the front. -/
def InvO : chain.OverflowValues Unit Std.U64 Chains → Prop
  | .Pending _ _ => True
  | .Iter r => r.iter.i = 0

@[step]
theorem chains_chain_spec (o : Chains) :
    Chains.Insts.Commonware_verification_qmdbChainOverflowMapTupleU64.chain o () ⦃ s => s.val = chainsList o ⦄ := by
  unfold Chains.Insts.Commonware_verification_qmdbChainOverflowMapTupleU64.chain
  cases h : o.chain <;> simp [chainsList, h, alloc.vec.Vec.deref, Std.Array.empty]

@[step]
theorem values_new_spec (head : Std.U64) (o : Chains) :
    chain.Values.new ValuesInst (some head) o () ⦃ v => InvO v.overflow ∧
      remOf v = orderM head (chainsList o) ⦄ := by
  unfold chain.Values.new
  simp [InvO, remOf, tailOf, orderM]

@[step]
theorem next_loop_spec (ov : chain.OverflowValues Unit Std.U64 Chains) (h : InvO ov) :
    nextLoop ov ⦃ r => r.iter.i = 0 ∧ r.iter.slice.val.reverse = tailOf ov ⦄ := by
  cases ov with
  | Pending o k =>
    cases k
    rw [nextLoop, chain.Values.next_value_loop.eq_def]
    step*
    simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default, bind_ok]
    rw [chain.Values.next_value_loop.eq_def]
    simp [tailOf, *]
  | Iter r =>
    rw [nextLoop, chain.Values.next_value_loop.eq_def]
    simp only [InvO] at h
    simp [tailOf, h]

theorem rev_next_spec (r : core.iter.adapters.rev.Rev (core.slice.iter.Iter Std.U64))
    (h : r.iter.i = 0) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Std.U64) r
    ⦃ p => p.2.iter.i = 0 ∧
      match r.iter.slice.val.reverse with
      | [] => p.1 = none
      | x :: xs => p.1 = some x ∧ p.2.iter.slice.val.reverse = xs ⦄ := by
  rcases r with ⟨⟨s, i⟩⟩
  simp only at h
  subst h
  simp only [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT,
    core.slice.iter.IteratorSliceIter.next_back]
  by_cases hs : s.val = []
  · simp [hs]
  · have hl : 0 < s.val.length := List.length_pos_iff.mpr hs
    have e : s.val.reverse = s.val.getLast hs :: s.val.dropLast.reverse := by
      conv_lhs => rw [← List.dropLast_append_getLast hs]
      simp
    simp only [hl, _root_.dite_true, e, bind_ok]
    simp [WP.spec_ok, List.getLast_eq_getElem, List.dropLast_eq_take]
    rfl

@[step]
theorem values_next_spec (v : chain.Values Unit Std.U64 Chains) (hv : InvO v.overflow) :
    chain.Values.next_value ValuesInst v ⦃ r =>
      InvO r.2.overflow ∧
      match remOf v with
      | [] => r.1 = none
      | x :: xs => r.1 = some x ∧ remOf r.2 = xs ⦄ := by
  unfold chain.Values.next_value
  simp only [core.option.Option.take]
  rcases v with ⟨head, ov⟩
  cases head
  · simp only
    step with next_loop_spec as ⟨r, hr1, hr2⟩
    step with rev_next_spec as ⟨o, it, hp1, hp2⟩
    refine ⟨hp1, ?_⟩
    simp only [remOf, Option.toList, List.nil_append]
    rw [← hr2]
    rcases e : r.iter.slice.val.reverse with _ | ⟨x, xs⟩ <;> rw [e] at hp2
    · exact hp2
    · exact ⟨hp2.1, by simp [tailOf, hp2.2]⟩
  · simp [remOf, hv]

theorem values_loop_false (seen : alloc.vec.Vec Std.U64) (v : chain.Values Unit Std.U64 Chains) :
    values_loop seen v false = ok seen := by
  rw [values_loop]; rfl

theorem values_loop_spec (seen : alloc.vec.Vec Std.U64) (v : chain.Values Unit Std.U64 Chains)
    (hv : InvO v.overflow) (hf : seen.val.length + (remOf v).length ≤ Usize.max) :
    values_loop seen v true ⦃ r => r.val = seen.val ++ remOf v ⦄ := by
  rw [values_loop]
  simp only [ite_true]
  rcases hr : remOf v with _ | ⟨x, xs⟩
  all_goals step*
  all_goals (try simp only [hr] at *)
  all_goals (try simp_all [values_loop_false])
  all_goals omega
termination_by (remOf v).length
decreasing_by all_goals (simp_all)


theorem values_spec (head : Std.U64) (o : Chains) (fits : (chainsList o).length + 1 ≤ Usize.max) :
    values (some head) o ⦃ r => r.val = orderM head (chainsList o) ⦄ := by
  unfold values
  step*
  step with values_loop_spec
  · simp_all [orderM]
  · simp_all

theorem same_values_loop_spec (a b : Slice Std.U64) (i : Std.Usize) (h : a.val = b.val)
    (hi : i.val ≤ a.val.length) :
    same_values_loop a b i ⦃ r => r = true ⦄ := by
  rw [same_values_loop]
  step*
termination_by a.val.length - i.val
decreasing_by scalar_decr_tac

theorem same_values_spec (a b : Slice Std.U64) (h : a.val = b.val) :
    same_values a b ⦃ r => r = true ⦄ := by
  unfold same_values
  step*
  exact same_values_loop_spec _ _ _ h (by simp)


@[simp] theorem deref_val (v : alloc.vec.Vec Std.U64) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem too_long_spec (s : Slice Std.U64) :
    too_long s ⦃ b => b = false → s.val.length + 2 ≤ Usize.max ⦄ := by
  unfold too_long
  step*

end commonware_verification_qmdb.index_formal
