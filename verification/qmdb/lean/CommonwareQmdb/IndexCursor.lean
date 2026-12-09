module

public import CommonwareQmdb.IndexModel

/-! # The cursor side of the chain interface

Proves `visit_spec` and `update_spec`, in terms of the models of `IndexModel.lean`, about production's `chain::Cursor`, together with `chains_spec_cursor`.
Checked; nothing here is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace commonware_verification_qmdb.index_formal
open claims.terms environment.harness
abbrev SI := index_formal.environment.harness.Slot.Insts.Commonware_verification_qmdbChainIndexEntryU64Tuple
abbrev OI := index_formal.environment.harness.Chains.Insts.Commonware_verification_qmdbChainOverflowMapTupleU64
abbrev TI := index_formal.environment.harness.Uncounted.Insts.Commonware_verification_qmdbChainTally
abbrev Cur := chain.Cursor Std.U64 Slot Chains Uncounted Unit

theorem ex_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

theorem next_over (cur : Cur) (c : alloc.vec.Vec Std.U64) (i : Std.Usize)
    (hst : cur.state = .Active (.Overflow i)) (ht : cur.taken = some c) (hi : i.val < c.length)
    (h0 : 0 < i.val) :
    chain.Cursor.next SI OI TI cur ⦃ r => ∃ i1 : Std.Usize, i1.val = i.val - 1 ∧
      r.1 = some (c.val[i.val - 1]'(by scalar_tac)) ∧ r.2.1 = {cur with state := .Active (.Overflow i1)} ∧
      ∀ x, (r.2.2 x).overflow = x.overflow ⦄ := by
  unfold chain.Cursor.next
  rw [hst]; simp only
  split
  · omega
  · step*
    rename_i h; rw [ht] at h; cases h
    refine ⟨i1, i1_post, by simp [t_post, i1_post], ?_, by simp⟩
    cases cur; simp_all

theorem next_over0 (cur : Cur) (i : Std.Usize)
    (hst : cur.state = .Active (.Overflow i)) (h0 : i.val = 0) :
    chain.Cursor.next SI OI TI cur ⦃ r => r.1 = none ∧ r.2.1 = {cur with state := .Done} ∧
      ∀ x, (r.2.2 x).overflow = x.overflow ⦄ := by
  unfold chain.Cursor.next
  rw [hst]; simp only
  split
  · simp
  · simp_all

theorem next_start (cur : Cur) (e : Slot)
    (hst : cur.state = .NeedNext none) (he : cur.entry = some e) :
    chain.Cursor.next SI OI TI cur ⦃ r => r.1 = some e.value ∧ r.2.1 = {cur with state := .Active .Head} ∧
      ∀ x, (r.2.2 x).overflow = x.overflow ⦄ := by
  unfold chain.Cursor.next
  rw [hst, he]; simp [SI, Slot.Insts.Commonware_verification_qmdbChainIndexEntryU64Tuple.get]

theorem next_head_none (cur : Cur)
    (hst : cur.state = .Active .Head) (ht : cur.taken = none) (ho : cur.overflow.chain = none) :
    chain.Cursor.next SI OI TI cur ⦃ r => r.1 = none ∧
      r.2.1 = {cur with taken := some (alloc.vec.Vec.new _), state := .Done} ∧
      ∀ x, (r.2.2 x).overflow = x.overflow ⦄ := by
  unfold chain.Cursor.next chain.Cursor.take_chain
  rw [hst, ht]; simp [OI, Chains.Insts.Commonware_verification_qmdbChainOverflowMapTupleU64.is_empty, ho]

theorem next_head_some (cur : Cur) (e : Slot) (c : alloc.vec.Vec Std.U64)
    (hst : cur.state = .Active .Head) (ht : cur.taken = none) (he : cur.entry = some e)
    (ho : cur.overflow.chain = some c) (hc : 0 < c.length) :
    chain.Cursor.next SI OI TI cur ⦃ r => ∃ i1 : Std.Usize, i1.val = c.length - 1 ∧
      r.1 = some (c.val[c.length - 1]'(by scalar_tac)) ∧
      r.2.1 = {cur with overflow := ⟨none⟩, taken := some c, state := .Active (.Overflow i1)} ∧
      ∀ x, (r.2.2 x).overflow = x.overflow ⦄ := by
  unfold chain.Cursor.next chain.Cursor.take_chain chain.Cursor.key
  rw [hst, ht, he]
  simp [OI, Chains.Insts.Commonware_verification_qmdbChainOverflowMapTupleU64.is_empty, ho,
    Chains.Insts.Commonware_verification_qmdbChainOverflowMapTupleU64.take, SI,
    Slot.Insts.Commonware_verification_qmdbChainIndexEntryU64Tuple.key, core.option.Option.take]
  split
  · rename_i h; simp [alloc.vec.Vec.length, h] at hc
  · step*
    refine ⟨i, by scalar_tac, by simp [i_post, i_post1, t_post], by simp [he], by simp⟩

theorem take_rev {α : Type} (l : List α) (n : Nat) (h : n < l.length) :
    (l.take (n + 1)).reverse = l[n] :: (l.take n).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.reverse_append]
  rfl

theorem visit_over (back : Cur → Chains) (seen : alloc.vec.Vec Std.U64) (cur : Cur)
    (c : alloc.vec.Vec Std.U64) (i : Std.Usize)
    (hst : cur.state = .Active (.Overflow i)) (ht : cur.taken = some c) (hi : i.val < c.length)
    (hs : seen.length + i.val < Usize.max) :
    visit_loop back seen cur true ⦃ r => r.1.val = seen.val ++ (c.val.take i.val).reverse ∧
      r.2.1 = cur.entry ∧ r.2.2.1 = cur.overflow ∧ r.2.2.2.1 = some c ∧ r.2.2.2.2.1 = .Done ⦄ := by
  unfold visit_loop
  simp only [ite_true]
  by_cases h0 : i.val = 0
  · obtain ⟨⟨a, b, d⟩, heq, h1, h2, -⟩ := ex_of_spec (next_over0 cur i hst h0)
    rw [heq]
    simp only at h1 h2
    subst h1 h2
    unfold visit_loop
    simp [ht, h0]
  · obtain ⟨⟨a, b, d⟩, heq, i1, hi1, h1, h2, -⟩ := ex_of_spec (next_over cur c i hst ht hi (by omega))
    rw [heq]
    simp only at h1 h2
    subst h1 h2
    step as ⟨seen1, seen1_post⟩
    refine Std.WP.spec_mono (visit_over _ seen1 {cur with state := .Active (.Overflow i1)} c i1 rfl ht (by scalar_tac) (by scalar_tac)) ?_
    rintro r ⟨r1, r2, r3, r4, r5⟩
    refine ⟨?_, r2, r3, r4, r5⟩
    rw [r1, seen1_post]
    have e : i.val = i1.val + 1 := by omega
    have e2 : i.val - 1 = i1.val := by omega
    simp only [e2, e]
    have hb : i1.val < c.val.length := by simp only [alloc.vec.Vec.length] at hi; omega
    rw [take_rev _ _ hb]
    simp only [Nat.add_sub_cancel, List.append_assoc, List.singleton_append]
termination_by i.val
decreasing_by scalar_tac

def chainsOf (chain : alloc.vec.Vec Std.U64) : Chains :=
  if chain.val = [] then ⟨none⟩ else ⟨some chain⟩

theorem chains_eq (chain : alloc.vec.Vec Std.U64) : chains chain = ok (chainsOf chain) := by
  unfold chains chainsOf
  by_cases h : chain.val = [] <;> simp [h]

theorem chains_spec_cursor (chain : alloc.vec.Vec Std.U64) :
    chains chain ⦃ o => chainsList o = chain.val ⦄ := by
  rw [chains_eq]; unfold chainsOf chainsList
  by_cases h : chain.val = [] <;> simp [h]

theorem chainsList_chainsOf (chain : alloc.vec.Vec Std.U64) : chainsList (chainsOf chain) = chain.val := by
  unfold chainsOf chainsList
  by_cases h : chain.val = [] <;> simp [h]

def takenList (cur : Cur) : List Std.U64 :=
  match cur.taken with
  | none => chainsList cur.overflow
  | some c => if c.val = [] then chainsList cur.overflow else c.val

theorem finish_spec (cur : Cur) (e : Slot) (he : cur.entry = some e)
    (hst : cur.state ≠ .EntryRemoved) :
    chain.Cursor.finish SI OI TI cur ⦃ r => r.1.entry = some e ∧
      chainsList r.1.overflow = takenList cur ∧ ∀ x, (r.2 x).overflow = x.overflow ⦄ := by
  unfold chain.Cursor.finish takenList
  rcases cur with ⟨en, ov, tk, st, ta⟩
  simp only at he hst ⊢
  subst he
  cases st <;> simp at hst <;> rcases tk with _ | c <;> simp [core.option.Option.take, chain.Cursor.key, SI, OI, Chains.Insts.Commonware_verification_qmdbChainOverflowMapTupleU64.put, Slot.Insts.Commonware_verification_qmdbChainIndexEntryU64Tuple.key, chainsList] <;>
    split <;> simp_all

theorem visit_loop_start (back : Cur → Chains) (head : Std.U64) (chain : alloc.vec.Vec Std.U64)
    (fits : chain.val.length + 2 ≤ Usize.max) :
    visit_loop back (alloc.vec.Vec.new _)
      {entry := some {value := head}, overflow := chainsOf chain, taken := none,
       state := .NeedNext none, tally := ()} true
    ⦃ r => r.1.val = orderM head chain.val ∧ r.2.1 = some {value := head} ∧ r.2.2.2.2.1 = .Done ⦄ := by
  unfold visit_loop
  simp only [ite_true]
  obtain ⟨⟨a, b, d⟩, heq, h1, h2, -⟩ := ex_of_spec (next_start
    {entry := some {value := head}, overflow := chainsOf chain, taken := none,
       state := .NeedNext none, tally := ()} _ rfl rfl)
  rw [heq]
  simp only at h1 h2
  subst h1 h2
  step as ⟨s1, s1_post⟩
  unfold visit_loop
  simp only [ite_true]
  by_cases hc : chain.val = []
  · have hco : (chainsOf chain).chain = none := by simp [chainsOf, hc]
    obtain ⟨⟨a, b, d⟩, heq, h1, h2, -⟩ := ex_of_spec (next_head_none ({entry := some {value := head}, overflow := chainsOf chain, taken := none, state := .Active .Head, tally := ()} : Cur) rfl rfl hco)
    rw [heq]
    simp only at h1 h2
    subst h1 h2
    unfold visit_loop
    simp [s1_post, orderM, hc]
  · have hco : (chainsOf chain).chain = some chain := by simp [chainsOf, hc]
    have hlen : 0 < chain.length := by
      simp only [alloc.vec.Vec.length]; exact List.length_pos_iff.mpr hc
    obtain ⟨⟨a, b, d⟩, heq, i1, hi1, h1, h2, -⟩ :=
      ex_of_spec (next_head_some ({entry := some {value := head}, overflow := chainsOf chain, taken := none, state := .Active .Head, tally := ()} : Cur) _ chain rfl rfl rfl hco hlen)
    rw [heq]
    simp only at h1 h2
    subst h1 h2
    step as ⟨s2, s2_post⟩
    refine Std.WP.spec_mono (visit_over _ s2 _ chain i1 rfl rfl (by scalar_tac)
      (by have : s2.val.length = 2 := (by simp [s2_post, s1_post]); scalar_tac)) ?_
    rintro r ⟨r1, r2, -, -, r5⟩
    refine ⟨?_, r2, r5⟩
    rw [r1, s2_post, s1_post, hi1]
    have hl : chain.length - 1 < chain.val.length := by simp only [alloc.vec.Vec.length] at hlen ⊢; omega
    have := take_rev chain.val (chain.length - 1) hl
    simp only [alloc.vec.Vec.length] at this hlen
    rw [Nat.sub_add_cancel hlen, List.take_length] at this
    simp only [orderM, this, alloc.vec.Vec.length]
    simp

theorem take_entry_eq (cur : Cur) :
    chain.Cursor.take_entry SI OI TI cur =
      ok (cur.entry, {cur with entry := none}, fun c => {cur with overflow := c.overflow}) := by
  unfold chain.Cursor.take_entry; simp [core.option.Option.take]

theorem visit_spec (head : Std.U64) (chain : alloc.vec.Vec Std.U64)
    (fits : chain.val.length + 2 ≤ Usize.max) :
    visit head chain ⦃ r => r.val = orderM head chain.val ++ [head] ⦄ := by
  unfold visit
  simp only [chains_eq, _root_.commonware_verification_qmdb.chain.Cursor.new, bind_tc_ok]
  step with visit_loop_start _ head chain fits as ⟨r, o, c, t, s, h1, h2, h3⟩
  subst h2 h3
  step with finish_spec {entry := some ⟨head⟩, overflow := c, taken := t, state := .Done, tally := ()} ⟨head⟩ rfl (by simp) as ⟨f, fb, f1, f2, f3⟩
  simp only [take_entry_eq, f1, bind_tc_ok]
  have hl : r.val.length < Usize.max := by simp [h1, orderM]; omega
  step*

abbrev UOut := Option Slot × Chains × Option (alloc.vec.Vec Std.U64) × chain.State × Uncounted ×
  Bool × (Chains → Chains)

theorem rev_set {α : Type} (l : List α) (j : Nat) (hj : j < l.length) (v : α) :
    (l.set j v).reverse = l.reverse.set (l.length - 1 - j) v := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.length_set, List.length_reverse] at h1 h2
    simp only [List.getElem_reverse, List.getElem_set, List.length_set, List.length_reverse]
    split <;> split <;> first | rfl | omega

theorem cupdate_head (cur : Cur) (e : Slot) (new : Std.U64)
    (hst : cur.state = .Active .Head) (he : cur.entry = some e) :
    chain.Cursor.update SI OI TI cur new ⦃ r => r.1 = {cur with entry := some ⟨new⟩} ∧
      ∀ x, (r.2 x).overflow = x.overflow ⦄ := by
  unfold chain.Cursor.update chain.Cursor.set_head
  rw [hst, he]
  simp [Slot.Insts.Commonware_verification_qmdbChainIndexEntryU64Tuple.get_mut]

theorem cupdate_over (cur : Cur) (c : alloc.vec.Vec Std.U64) (j : Std.Usize) (new : Std.U64)
    (hst : cur.state = .Active (.Overflow j)) (ht : cur.taken = some c) (hj : j.val < c.length) :
    chain.Cursor.update SI OI TI cur new ⦃ r => ∃ c' : alloc.vec.Vec Std.U64, c'.val = c.val.set j.val new ∧
      r.1 = {cur with taken := some c'} ∧ ∀ x, (r.2 x).overflow = x.overflow ⦄ := by
  unfold chain.Cursor.update
  rw [hst, ht]
  simp only
  step*
  refine ⟨index_mut_back new, ?_, rfl, fun _ => trivial⟩
  simp [index_mut_back_post]

theorem cinsert_done (cur : Cur) (t : alloc.vec.Vec Std.U64) (new : Std.U64)
    (hst : cur.state = .Done) (ht : cur.taken = some t) (hl : t.val.length + 1 ≤ Usize.max) :
    chain.Cursor.insert SI OI TI cur new ⦃ r => ∃ t' : alloc.vec.Vec Std.U64, t'.val = new :: t.val ∧
      r.1 = {cur with taken := some t'} ∧ ∀ x, (r.2 x).overflow = x.overflow ⦄ := by
  unfold chain.Cursor.insert chain.Cursor.take_chain chain.insert_at
  rw [hst, ht]
  simp [TI, Uncounted.Insts.Commonware_verification_qmdbChainTally.item_added]
  rw [ht]
  simp only
  split
  · rename_i h0
    step*
    have h := congrArg (fun x : Std.Usize => x.val) h0
    simp only [UScalar.ofNatCore_val_eq] at h
    have hnil : t.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
    refine ⟨chain2, ?_, by rw [hst], fun _ => trivial⟩
    rw [chain2_post, hnil]; rfl
  · rename_i h0
    step*
    refine ⟨chain2, by simp [chain2_post], by rw [hst], fun _ => trivial⟩

theorem appended_over (back : Cur → Chains) (cur : Cur) (c : alloc.vec.Vec Std.U64) (i : Std.Usize)
    (hb : ∀ x, back x = x.overflow)
    (hst : cur.state = .Active (.Overflow i)) (ht : cur.taken = some c) (hi : i.val < c.length) :
    appended_loop back cur true ⦃ r =>
      r.1 = cur.entry ∧ r.2.1 = cur.overflow ∧ r.2.2.1 = some c ∧ r.2.2.2.1 = .Done ∧
      ∀ x, r.2.2.2.2.2 x = x ⦄ := by
  unfold appended_loop
  simp only [ite_true]
  by_cases h0 : i.val = 0
  · obtain ⟨⟨a, b, d⟩, heq, h1, h2, h3⟩ := ex_of_spec (next_over0 cur i hst h0)
    rw [heq]
    simp only at h1 h2 h3
    subst h1 h2
    unfold appended_loop
    simp [ht, hb, h3]
  · obtain ⟨⟨a, b, d⟩, heq, i1, hi1, h1, h2, h3⟩ :=
      ex_of_spec (next_over cur c i hst ht hi (by omega))
    rw [heq]
    simp only at h1 h2 h3
    subst h1 h2
    simp only [bind_tc_eq, bind_ok]
    exact appended_over (fun x => back {cur with overflow := (d x).overflow})
      {cur with state := .Active (.Overflow i1)} c i1 (by intro x; rw [hb]; exact h3 x) rfl ht
      (by scalar_tac)
termination_by i.val
decreasing_by scalar_tac

theorem appended_head (back : Cur → Chains) (head : Std.U64) (chain : alloc.vec.Vec Std.U64)
    (hb : ∀ x, back x = x.overflow) :
    appended_loop back
      {entry := some {value := head}, overflow := chainsOf chain, taken := none,
       state := .Active .Head, tally := ()} true
    ⦃ r => r.1 = some {value := head} ∧ r.2.2.2.1 = .Done ∧ r.2.1 = ⟨none⟩ ∧
      r.2.2.1.map (·.val) = some chain.val ∧ ∀ x, r.2.2.2.2.2 x = x ⦄ := by
  unfold appended_loop
  simp only [ite_true]
  by_cases hc : chain.val = []
  · have hco : (chainsOf chain).chain = none := by simp [chainsOf, hc]
    obtain ⟨⟨a, b, d'⟩, heq', h1', h2', h3'⟩ := ex_of_spec (next_head_none ({entry := some {value := head}, overflow := chainsOf chain, taken := none, state := .Active .Head, tally := ()} : Cur) rfl rfl hco)
    rw [heq']
    simp only at h1' h2' h3'
    subst h1' h2'
    unfold appended_loop
    simp [hb, h3', hc, chainsOf]
  · have hco : (chainsOf chain).chain = some chain := by simp [chainsOf, hc]
    have hlen : 0 < chain.length := by
      simp only [alloc.vec.Vec.length]; exact List.length_pos_iff.mpr hc
    obtain ⟨⟨a, b, d'⟩, heq', i1, hi1, h1', h2', h3'⟩ :=
      ex_of_spec (next_head_some ({entry := some {value := head}, overflow := chainsOf chain, taken := none, state := .Active .Head, tally := ()} : Cur) _ chain rfl rfl rfl hco hlen)
    rw [heq']
    simp only at h1' h2' h3'
    subst h1' h2'
    simp only [bind_tc_eq, bind_ok]
    refine Std.WP.spec_mono (appended_over _ _ chain i1 ?_ rfl rfl
      (by simp only [alloc.vec.Vec.length] at hi1 hlen ⊢; omega)) ?_
    · intro x; simp only [hb, h3']
    rintro r ⟨r1, r2, r3, r4, r5⟩
    exact ⟨r1, r4, r2, by simp [r3], r5⟩

theorem appended_start (back : Cur → Chains) (head : Std.U64) (chain : alloc.vec.Vec Std.U64)
    (hb : ∀ x, back x = x.overflow) :
    appended_loop back
      {entry := some {value := head}, overflow := chainsOf chain, taken := none,
       state := .NeedNext none, tally := ()} true
    ⦃ r => r.1 = some {value := head} ∧ r.2.2.2.1 = .Done ∧ r.2.1 = ⟨none⟩ ∧
      r.2.2.1.map (·.val) = some chain.val ∧ ∀ x, r.2.2.2.2.2 x = x ⦄ := by
  unfold appended_loop
  simp only [ite_true]
  obtain ⟨⟨a, b, d⟩, heq, h1, h2, h3⟩ := ex_of_spec (next_start
    {entry := some {value := head}, overflow := chainsOf chain, taken := none,
       state := .NeedNext none, tally := ()} _ rfl rfl)
  rw [heq]
  simp only at h1 h2 h3
  subst h1 h2
  simp only [bind_tc_eq, bind_ok]
  exact appended_head _ head chain (by intro x; rw [hb]; exact h3 x)

theorem appended_spec (head : Std.U64) (chain : alloc.vec.Vec Std.U64) (new : Std.U64)
    (fits : chain.val.length + 2 ≤ Usize.max) :
    appended head chain new ⦃ r => r.1 = some head ∧ chainsList r.2 = new :: chain.val ⦄ := by
  have hs := appended_start (fun c1 => let ⟨ _, c2, _, _, _ ⟩ := c1; c2) head chain (fun x => rfl)
  unfold appended
  simp only [chains_eq, _root_.commonware_verification_qmdb.chain.Cursor.new, bind_tc_ok]
  step with hs as ⟨o, c, t, s, back, h1, hs', hc, ht', h2⟩
  obtain ⟨t', rfl, htv⟩ : ∃ t', t = some t' ∧ t'.val = chain.val := by
    cases t <;> simp_all
  subst h1 hs' hc
  step with cinsert_done as ⟨cu, cb', t2, ht2, cu1, cu2⟩
  case ht => rfl
  case hl => rw [htv]; omega
  subst cu1
  step with finish_spec as ⟨fc, fb, f1, f2, f3⟩
  case he => rfl
  simp only [take_entry_eq, f1, bind_tc_ok]
  simp [h2, cu2, f3, f2, takenList, ht2, htv]

theorem updated_over (back : Cur → Chains) (steps : Std.Usize) (cur : Cur)
    (c : alloc.vec.Vec Std.U64) (i stepped : Std.Usize) (hb : ∀ x, back x = x.overflow)
    (hst : cur.state = .Active (.Overflow i)) (ht : cur.taken = some c) (hi : i.val < c.length)
    (hle : stepped.val ≤ steps.val) (hreach : steps.val - stepped.val ≤ i.val) :
    updated_loop back steps cur stepped ⦃ r =>
      r.1 = cur.entry ∧ r.2.1 = cur.overflow ∧ r.2.2.1 = some c ∧
      (∃ j : Std.Usize, j.val = i.val - (steps.val - stepped.val) ∧
        r.2.2.2.1 = .Active (.Overflow j)) ∧
      ∀ x, r.2.2.2.2.2 x = x ⦄ := by
  unfold updated_loop
  split
  · rename_i hlt
    obtain ⟨⟨a, b, d⟩, heq, i1, hi1, h1, h2, h3⟩ :=
      ex_of_spec (next_over cur c i hst ht hi (by scalar_tac))
    rw [heq]
    simp only at h1 h2 h3
    subst h1 h2
    simp only [bind_tc_eq, bind_ok]
    step as ⟨stepped1, stepped1_post⟩
    refine Std.WP.spec_mono (updated_over (fun x => back {cur with overflow := (d x).overflow})
      steps {cur with state := .Active (.Overflow i1)} c i1 stepped1
      (by intro x; rw [hb]; exact h3 x) rfl ht (by scalar_tac) (by scalar_tac) (by scalar_tac)) ?_
    rintro r ⟨r1, r2, r3, ⟨j, hj, hs⟩, r5⟩
    exact ⟨r1, r2, r3, ⟨j, by scalar_tac, hs⟩, r5⟩
  · rename_i hge
    simp [hb, ht]
    exact ⟨i, by scalar_tac, hst⟩
termination_by steps.val - stepped.val
decreasing_by scalar_tac

theorem updated_head (back : Cur → Chains) (head : Std.U64) (chain : alloc.vec.Vec Std.U64)
    (steps s1 : Std.Usize) (hb : ∀ x, back x = x.overflow) (hs1 : s1.val = 1) (h1 : 1 ≤ steps.val)
    (h2 : steps.val ≤ chain.val.length + 1) :
    updated_loop back steps
      {entry := some {value := head}, overflow := chainsOf chain, taken := none,
       state := .Active .Head, tally := ()} s1
    ⦃ r => r.1 = some {value := head} ∧ (∀ x, r.2.2.2.2.2 x = x) ∧
      ((steps.val = 1 ∧ r.2.2.2.1 = .Active .Head ∧ r.2.2.1 = none ∧ r.2.1 = chainsOf chain) ∨
       (2 ≤ steps.val ∧ ∃ j : Std.Usize, j.val = chain.val.length + 1 - steps.val ∧
          r.2.2.2.1 = .Active (.Overflow j) ∧ r.2.2.1 = some chain ∧ r.2.1 = ⟨none⟩)) ⦄ := by
  unfold updated_loop
  split
  · rename_i hlt
    have hc : chain.val ≠ [] := by
      intro h; simp [h] at h2; scalar_tac
    have hco : (chainsOf chain).chain = some chain := by simp [chainsOf, hc]
    have hlen : 0 < chain.length := by
      simp only [alloc.vec.Vec.length]; exact List.length_pos_iff.mpr hc
    obtain ⟨⟨a, b, d'⟩, heq', i1, hi1, h1', h2', h3'⟩ :=
      ex_of_spec (next_head_some ({entry := some {value := head}, overflow := chainsOf chain, taken := none, state := .Active .Head, tally := ()} : Cur) _ chain rfl rfl rfl hco hlen)
    rw [heq']
    simp only at h1' h2' h3'
    subst h1' h2'
    simp only [bind_tc_eq, bind_ok]
    step as ⟨s2, s2_post⟩
    refine Std.WP.spec_mono (updated_over _ steps _ chain i1 s2 ?_ rfl rfl
      (by simp only [alloc.vec.Vec.length] at hi1 hlen ⊢; omega) (by scalar_tac)
      (by simp only [alloc.vec.Vec.length] at hi1; scalar_tac)) ?_
    · intro x; simp only [hb, h3']
    rintro r ⟨r1, r2, r3, ⟨j, hj, hs⟩, r5⟩
    refine ⟨r1, r5, Or.inr ⟨by scalar_tac, j, ?_, hs, r3, r2⟩⟩
    simp only [alloc.vec.Vec.length] at hi1
    scalar_tac
  · rename_i hge
    simp [hb]
    scalar_tac

theorem updated_start (back : Cur → Chains) (head : Std.U64) (chain : alloc.vec.Vec Std.U64)
    (steps : Std.Usize) (hb : ∀ x, back x = x.overflow) (h1 : 1 ≤ steps.val)
    (h2 : steps.val ≤ chain.val.length + 1) :
    updated_loop back steps
      {entry := some {value := head}, overflow := chainsOf chain, taken := none,
       state := .NeedNext none, tally := ()} 0#usize
    ⦃ r => r.1 = some {value := head} ∧ (∀ x, r.2.2.2.2.2 x = x) ∧
      ((steps.val = 1 ∧ r.2.2.2.1 = .Active .Head ∧ r.2.2.1 = none ∧ r.2.1 = chainsOf chain) ∨
       (2 ≤ steps.val ∧ ∃ j : Std.Usize, j.val = chain.val.length + 1 - steps.val ∧
          r.2.2.2.1 = .Active (.Overflow j) ∧ r.2.2.1 = some chain ∧ r.2.1 = ⟨none⟩)) ⦄ := by
  unfold updated_loop
  split
  · obtain ⟨⟨a, b, d⟩, heq, ha, hb', h3⟩ := ex_of_spec (next_start
      {entry := some {value := head}, overflow := chainsOf chain, taken := none,
         state := .NeedNext none, tally := ()} _ rfl rfl)
    rw [heq]
    simp only at ha hb' h3
    subst ha hb'
    simp only [bind_tc_eq, bind_ok]
    step as ⟨s1, s1_post⟩
    exact updated_head _ head chain steps s1 (by intro x; rw [hb]; exact h3 x) (by scalar_tac) h1 h2
  · scalar_tac

theorem updated_spec (head : Std.U64) (chain : alloc.vec.Vec Std.U64) (steps : Std.Usize)
    (new : Std.U64) (fits : chain.val.length + 2 ≤ Usize.max) (h1 : 1 ≤ steps.val)
    (h2 : steps.val ≤ chain.val.length + 1) :
    updated head chain steps new ⦃ r => ∃ h, r.1 = some h ∧
      orderM h (chainsList r.2) = (orderM head chain.val).set (steps.val - 1) new ⦄ := by
  have hs := updated_start (fun c1 => let ⟨ _, c2, _, _, _ ⟩ := c1; c2) head chain steps
    (fun x => rfl) h1 h2
  unfold updated
  simp only [chains_eq, _root_.commonware_verification_qmdb.chain.Cursor.new, bind_tc_ok]
  step with hs as ⟨o, c, t, s, back, he, hback, h3⟩
  subst he
  rcases h3 with ⟨hone, hst, ht, hc⟩ | ⟨htwo, j, hj, hst, ht, hc⟩
  · subst hst ht hc
    step with cupdate_head as ⟨cu, cb', cu1, cu2⟩
    case he => rfl
    subst cu1
    step with finish_spec as ⟨fc, fb, f1, f2, f3⟩
    case he => rfl
    simp only [take_entry_eq, f1, bind_tc_ok]
    simp [hback, cu2, f3, f2, takenList, chainsList_chainsOf, orderM, hone]
  · subst hst ht hc
    have hjl : j.val < chain.length := by simp only [alloc.vec.Vec.length]; omega
    step with cupdate_over as ⟨cu, cb', c', hc', cu1, cu2⟩
    subst cu1
    step with finish_spec as ⟨fc, fb, f1, f2, f3⟩
    case he => rfl
    simp only [take_entry_eq, f1, bind_tc_ok]
    have hne : chain.val ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hcne : c'.val ≠ [] := by rw [hc']; simpa using hne
    have e : steps.val - 1 = (chain.val.length - 1 - j.val) + 1 := by omega
    have hrev := rev_set chain.val j.val (by omega) new
    simp [hback, cu2, f3, f2, takenList, hcne, hc', orderM, e, List.set_cons_succ, hrev, hne]

end commonware_verification_qmdb.index_formal
