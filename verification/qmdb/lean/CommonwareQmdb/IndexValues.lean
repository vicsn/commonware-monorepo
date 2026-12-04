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
open claims.terms model harness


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

theorem order_loop_spec (s : Slice Std.U64) (out : alloc.vec.Vec Std.U64) (i : Std.Usize)
    (hi : i.val ≤ s.val.length) (hf : out.val.length + i.val ≤ Usize.max) :
    order_loop s out i ⦃ r => r.val = out.val ++ (s.val.take i.val).reverse ⦄ := by
  unfold order_loop
  step*
  · scalar_tac
  · have ht := iv_take_succ_eq s.val i1.val (by omega)
    rw [r_post, out1_post, i2_post, show i.val = i1.val + 1 by omega, ]
    rw [ht]; simp [-List.take_append_getElem]
  · have : i.val = 0 := by scalar_tac
    simp [this]
termination_by i.val
decreasing_by scalar_decr_tac

theorem order_spec (head : Std.U64) (s : Slice Std.U64) (h : s.val.length + 1 ≤ Usize.max) :
    order head s ⦃ r => r.val = orderM head s.val ⦄ := by
  unfold order
  step*
  · step with order_loop_spec
    simp_all [orderM]


theorem iv_rev_take_succ (l : List Std.U64) (i : Nat) (h : i < l.length) :
    (l.take (i + 1)).reverse = l[i] :: (l.take i).reverse := by
  rw [iv_take_succ_eq l i h]; simp [-List.take_append_getElem]

abbrev ValuesInst := Chains.Insts.Commonware_verification_qmdbChainOverflowMapTupleU64

def tailOf (v : chain.Values Unit Std.U64 Chains) : List Std.U64 :=
  match v.rest with
  | none => (chainsList v.overflow).reverse
  | some s => (s.val.take v.left.val).reverse

def remOf (v : chain.Values Unit Std.U64 Chains) : List Std.U64 := v.head.toList ++ tailOf v

def InvV (v : chain.Values Unit Std.U64 Chains) : Prop :=
  match v.rest with
  | none => True
  | some s => v.left.val ≤ s.val.length

@[step]
theorem chains_chain_spec (o : Chains) :
    Chains.Insts.Commonware_verification_qmdbChainOverflowMapTupleU64.chain o () ⦃ s => s.val = chainsList o ⦄ := by
  unfold Chains.Insts.Commonware_verification_qmdbChainOverflowMapTupleU64.chain
  cases h : o.chain <;> simp [chainsList, h, alloc.vec.Vec.deref, Std.Array.empty]

@[step]
theorem values_new_spec (head : Std.U64) (o : Chains) :
    chain.Values.new ValuesInst (some head) o () ⦃ v => v.overflow = o ∧ InvV v ∧ remOf v = orderM head (chainsList o) ⦄ := by
  unfold chain.Values.new
  simp [InvV, remOf, tailOf, orderM]

@[step]
theorem values_next_value_spec (v : chain.Values Unit Std.U64 Chains) (hv : InvV v) :
    chain.Values.next_value ValuesInst v ⦃ r => r.2.overflow = v.overflow ∧ InvV r.2 ∧
      match remOf v with
      | [] => r.1 = none
      | x :: xs => r.1 = some x ∧ remOf r.2 = xs ⦄ := by
  unfold chain.Values.next_value chain.Values.probe
  simp only [core.option.Option.take]
  rcases v with ⟨head, ov, k, rest, left⟩
  cases head
  · cases k; cases rest
    · simp [core.option.Option.is_none]
      step*
      · have hl : x.val.length = 0 := by scalar_tac
        have : chainsList ov = [] := by rw [← x_post]; exact List.length_eq_zero_iff.mp hl
        simp [InvV, remOf, tailOf, this]
      · have hl : x.val.length = i1.val + 1 := by scalar_tac
        have e : (chainsList ov).reverse = x.val[i1.val] :: (x.val.take i1.val).reverse := by
          rw [← x_post, ← iv_rev_take_succ _ _ (by omega), ← hl, List.take_length]
        refine ⟨by simp [InvV]; omega, ?_⟩
        simp [remOf, tailOf, e, t2_post]
    · simp [core.option.Option.is_none]
      step*
      · simp [InvV, remOf, tailOf]
      · simp only [InvV] at hv; scalar_tac
      · simp only [InvV] at hv
        have hl : left.val = i1.val + 1 := by scalar_tac
        refine ⟨by simp [InvV]; omega, ?_⟩
        simp only [remOf, tailOf, hl]
        rw [iv_rev_take_succ _ _ (by omega)]
        simp [t2_post]
  · cases rest <;> simp [InvV, remOf, tailOf] at hv ⊢ <;> exact hv


theorem values_loop_false (seen : alloc.vec.Vec Std.U64) (v : chain.Values Unit Std.U64 Chains) :
    values_loop seen v false = ok seen := by
  rw [values_loop]; rfl

theorem values_loop_spec (seen : alloc.vec.Vec Std.U64) (v : chain.Values Unit Std.U64 Chains)
    (hv : InvV v) (hf : seen.val.length + (remOf v).length ≤ Usize.max) :
    values_loop seen v true ⦃ r => r.val = seen.val ++ remOf v ⦄ := by
  rw [values_loop]
  simp only [ite_true]
  have e : ({ v with key := () } : chain.Values Unit Std.U64 Chains) = v := rfl
  rw [e]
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
  have e : ({ values with key := () } : chain.Values Unit Std.U64 Chains) = values := rfl
  rw [e]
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
