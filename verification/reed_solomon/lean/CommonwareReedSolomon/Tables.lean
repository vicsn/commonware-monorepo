module
public import CommonwareReedSolomon.Reference

/-! # The logarithm tables

What production's `fill_exp_log` writes: `TableSpec`. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.tables
open Aeneas Aeneas.Std
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.reference
@[expose] public section

/-- A table of `GF_ORDER` elements. -/
abbrev Table := Array Std.U16 65536#usize

/-- Entry `k` of a table, as a number. -/
def get (a : Table) (k : Nat) : Nat := (a.val[k]!).val

theorem get_lt (a : Table) (k : Nat) : get a k < 65536 := by
  unfold get; scalar_tac

theorem get_index (a : Table) (i : Std.Usize) (h : i.val < a.val.length) :
    (a.val[i.val]).val = get a i.val := by
  simp [get, List.getElem?_eq_getElem h]

theorem get_eq (a : Table) (n : Nat) (h : n < a.val.length) : (a.val[n]'h).val = get a n := by
  simp [get, List.getElem?_eq_getElem h]

theorem get_set (a : Table) (i : Std.Usize) (x : Std.U16) (k : Nat) (hi : i.val < 65536) :
    get (a.set i x) k = if k = i.val then x.val else get a k := by
  unfold get
  have hlen : a.val.length = 65536 := by simp
  by_cases h : k = i.val
  · subst h; simp [hi, hlen]
  · simp [h]

theorem fill_polynomial_logarithms_loop.spec (exp : Table) (state : Std.Usize) (i : Std.U16)
    (hs : state.val = pw i.val) (hinv : ∀ j < i.val, get exp (pw j) = j) :
    engine.field.fill_polynomial_logarithms_loop exp state i ⦃ r =>
      ∀ j < 65535, get r (pw j) = j ⦄ := by
  unfold engine.field.fill_polynomial_logarithms_loop
  simp only [engine.field.GF_MODULUS]
  have hnb := numBits_ge
  have hst : state.val < 65536 := by rw [hs]; exact pw_lt _
  step*
  have hs1 := shift_val state state1 hst state1_post
  have hi : i.val < 65535 := by scalar_tac
  have hinv' : ∀ j < i.val + 1, get a (pw j) = j := by
    intro j hj
    rw [a_post, get_set _ _ _ _ hst]
    by_cases h : j = i.val
    · subst h; simp [hs]
    · have : pw j ≠ state.val := by
        rw [hs]; intro e; exact h (pw_inj _ _ (by omega) (by omega) e)
      simp [this]; exact hinv j (by omega)
  have hnext : pw (i.val + 1) = tx state.val := by
    rw [pw, Function.iterate_succ_apply', ← pw, ← hs]
  split
  · rename_i hge
    have hge' : 65536 ≤ 2 * state.val := by
      have : engine.field.GF_ORDER.val ≤ state1.val := by scalar_tac
      simp [engine.field.GF_ORDER] at this
      omega
    step as ⟨i1, hi1⟩
    have hi1' : i1.val = i.val + 1 := by scalar_tac
    exact fill_polynomial_logarithms_loop.spec a _ i1 (by
      rw [UScalar.val_xor, hs1, hi1', hnext, tx_rust _ hst]
      simp [hge', engine.field.GF_POLYNOMIAL]) (by rw [hi1']; exact hinv')
  · rename_i hge
    have hge' : ¬ 65536 ≤ 2 * state.val := by
      have : ¬ engine.field.GF_ORDER.val ≤ state1.val := by scalar_tac
      simp [engine.field.GF_ORDER] at this
      omega
    step as ⟨i1, hi1⟩
    have hi1' : i1.val = i.val + 1 := by scalar_tac
    exact fill_polynomial_logarithms_loop.spec a _ i1 (by
      rw [hs1, hi1', hnext, tx_rust _ hst]
      simp [hge']) (by rw [hi1']; exact hinv')
termination_by 65535 - i.val
decreasing_by all_goals scalar_decr_tac

/-- `exp` holds the discrete logarithm of every polynomial, and `GF_MODULUS` for zero. -/
def IsDlog (exp : Table) : Prop := (∀ j < 65535, get exp (pw j) = j) ∧ get exp 0 = 65535

@[step] theorem fill_polynomial_logarithms.spec (exp : Table) :
    engine.field.fill_polynomial_logarithms exp ⦃ r => IsDlog r ⦄ := by
  unfold engine.field.fill_polynomial_logarithms
  step with fill_polynomial_logarithms_loop.spec as ⟨exp1, h1⟩
  · simp [pw]
  · step as ⟨r, hr⟩
    subst hr
    constructor
    · intro j hj
      rw [get_set _ _ _ _ (by simp)]
      have := pw_ne_zero j
      simp [this]; exact h1 j hj
    · rw [get_set _ _ _ _ (by simp)]
      simp [engine.field.GF_MODULUS]

/-- The polynomial with Cantor coordinates `k`, from the first `i` basis elements. -/
abbrev cpoly (k i : Nat) : Nat := xsum (fun k => cantor[k]!) k i

theorem fill_cantor_polynomials_loop0_loop0.spec (log : Table) (basis : Std.U16)
    (width j : Std.Usize) (n : Nat) (hn : n < 16) (hw : width.val = 2 ^ n)
    (hb : basis.val = cantor[n]!) (hj : j.val ≤ width.val)
    (hinv : ∀ k < width.val + j.val, get log k = cpoly k (n + 1)) :
    engine.field.fill_cantor_polynomials_loop0_loop0 log basis width j ⦃ r =>
      ∀ k < 2 ^ (n + 1), get r k = cpoly k (n + 1) ⦄ := by
  unfold engine.field.fill_cantor_polynomials_loop0_loop0
  have hw' : width.val ≤ 32768 := by
    rw [hw]; exact Nat.pow_le_pow_right (by decide) (by omega) |>.trans (by decide : 2 ^ 15 ≤ 32768)
  step*
  · intro k hk
    have hjw : j.val < 2 ^ n := by rw [← hw]; scalar_tac
    rw [a_post, get_set _ _ _ _ (by scalar_tac)]
    by_cases h : k = i1.val
    · have hiv : i.val = cpoly j.val n := by
        rw [i_post, get_index _ _ (by scalar_tac), hinv _ (by scalar_tac)]
        exact xsum_of_lt _ _ _ _ hjw (by omega)
      simp only [h, ite_true]
      rw [i2_post, UScalar.val_xor, hiv, hb, i1_post, hw]
      exact (xsum_add_two_pow _ _ _ hjw).symm
    · simp only [h, ite_false]
      exact hinv k (by scalar_tac)
termination_by width.val - j.val
decreasing_by all_goals scalar_decr_tac

theorem fill_cantor_polynomials_loop0.spec (log : Table) (i : Std.Usize) (hi : i.val ≤ 16)
    (hinv : ∀ k < 2 ^ i.val, get log k = cpoly k i.val) :
    engine.field.fill_cantor_polynomials_loop0 log i ⦃ r =>
      ∀ k < 65536, get r k = toPoly k ⦄ := by
  unfold engine.field.fill_cantor_polynomials_loop0
  simp only [engine.field.GF_BITS]
  have hnb := numBits_ge
  have hsz := usize_size_ge
  step*
  · have hlt : i.val < 16 := by scalar_tac
    have hw : width.val = 2 ^ i.val := by
      rw [width_post, Nat.shiftLeft_eq, Nat.one_mul]
      apply Nat.mod_eq_of_lt
      have : 2 ^ i.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hb : basis.val = cantor[i.val]! := by
      rw [basis_post, ← cantor_basis_get i.val hlt]
      simp [hlt]
    step with fill_cantor_polynomials_loop0_loop0.spec log basis width 0#usize i.val hlt hw hb
      as ⟨log1, hlog1⟩
    · intro k hk
      rw [hinv k (by simpa [hw] using hk)]
      exact (xsum_of_lt _ _ _ _ (by simpa [hw] using hk) (by omega)).symm
    · step as ⟨i1, hi1⟩
      have hi1' : i1.val = i.val + 1 := by scalar_tac
      exact fill_cantor_polynomials_loop0.spec log1 i1 (by scalar_tac) (by rw [hi1']; exact hlog1)
  · have : i.val = 16 := by scalar_tac
    rw [this] at hinv
    exact hinv
termination_by 16 - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem fill_cantor_polynomials.spec (log : Table) :
    engine.field.fill_cantor_polynomials log ⦃ r => ∀ k < 65536, get r k = toPoly k ⦄ := by
  unfold engine.field.fill_cantor_polynomials
  step as ⟨a, ha⟩
  apply fill_cantor_polynomials_loop0.spec a 0#usize (by simp)
  intro k hk
  have : k = 0 := by simpa using hk
  subst this
  rw [ha, get_set _ _ _ _ (by simp)]
  simp [xsum]

theorem fill_logarithms_loop.spec (exp log : Table) (i : Std.Usize) (hi : i.val ≤ 65536)
    (hdone : ∀ k < i.val, get log k = get exp (toPoly k))
    (htodo : ∀ k, i.val ≤ k → k < 65536 → get log k = toPoly k) :
    engine.field.fill_logarithms_loop exp log i ⦃ r =>
      ∀ k < 65536, get r k = get exp (toPoly k) ⦄ := by
  unfold engine.field.fill_logarithms_loop
  simp only [engine.field.GF_ORDER]
  step*
  · intro k hk
    rw [a_post, get_set _ _ _ _ (by scalar_tac)]
    by_cases h : k = i.val
    · simp only [h, ite_true]
      rw [i2_post, get_index _ _ (by scalar_tac), i1_post, U16.cast_Usize_val_eq, polynomial_post,
        get_index _ _ (by scalar_tac), htodo i.val (Nat.le_refl _) (by scalar_tac)]
    · simp only [h, ite_false]
      exact hdone k (by scalar_tac)
  · intro k hk1 hk2
    rw [a_post, get_set _ _ _ _ (by scalar_tac)]
    have : k ≠ i.val := by scalar_tac
    simp only [this, ite_false]
    exact htodo k (by scalar_tac) hk2
termination_by 65536 - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem fill_logarithms.spec (exp log : Table) (h : ∀ k < 65536, get log k = toPoly k) :
    engine.field.fill_logarithms exp log ⦃ r => ∀ k < 65536, get r k = get exp (toPoly k) ⦄ := by
  unfold engine.field.fill_logarithms
  exact fill_logarithms_loop.spec exp log 0#usize (by simp) (by simp) (fun k _ hk => h k hk)

theorem fill_exponentials_loop.spec (exp log : Table) (i : Std.Usize) (hi : i.val ≤ 65536)
    (hinj : ∀ a b, a < 65536 → b < 65536 → get log a = get log b → a = b)
    (hinv : ∀ k < i.val, get exp (get log k) = k) :
    engine.field.fill_exponentials_loop exp log i ⦃ r =>
      ∀ k < 65536, get r (get log k) = k ⦄ := by
  unfold engine.field.fill_exponentials_loop
  simp only [engine.field.GF_ORDER]
  step*
  · intro k hk
    have hi2 : i2.val = get log i.val := by
      rw [i2_post, U16.cast_Usize_val_eq, i1_post, get_index _ _ (by scalar_tac)]
    have hlt : i.val < 65536 := by scalar_tac
    rw [a_post, get_set _ _ _ _ (by rw [hi2]; exact get_lt _ _), hi2]
    by_cases h : k = i.val
    · subst h
      simp only [ite_true]
      rw [i3_post, UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt hlt
    · have : get log k ≠ get log i.val := fun e => h (hinj _ _ (by scalar_tac) hlt e)
      simp only [this, ite_false]
      exact hinv k (by scalar_tac)
termination_by 65536 - i.val
decreasing_by all_goals scalar_decr_tac

@[step] theorem fill_exponentials.spec (exp log : Table)
    (hinj : ∀ a b, a < 65536 → b < 65536 → get log a = get log b → a = b) :
    engine.field.fill_exponentials exp log ⦃ r => ∃ e : Table,
      (∀ k < 65536, get e (get log k) = k) ∧
      ∀ n, get r n = if n = 65535 then get e 0 else get e n ⦄ := by
  unfold engine.field.fill_exponentials
  step with fill_exponentials_loop.spec exp log 0#usize (by simp) hinj (by simp) as ⟨e, he⟩
  step*
  refine ⟨e, he, ?_⟩
  intro n
  rw [r_post, get_set _ _ _ _ (by rw [i1_post]; simp [engine.field.GF_MODULUS])]
  rw [i1_post, i_post]
  simp [engine.field.GF_MODULUS, get]

/-- What the tables hold: every element but zero is the power of `x` that its logarithm names,
and the exponentiation table lists the powers of `x`, in Cantor coordinates. -/
structure TableSpec (exp log : Table) : Prop where
  log_lt : ∀ a, a ≠ 0 → a < 65536 → get log a < 65535
  log_pw : ∀ a, a ≠ 0 → a < 65536 → pw (get log a) = toPoly a
  log_zero : get log 0 = 65535
  exp_pw : ∀ n < 65536, toPoly (get exp n) = pw n

@[step] theorem fill_exp_log.spec (exp log : Table) :
    engine.field.fill_exp_log exp log ⦃ r => TableSpec r.1 r.2 ⦄ := by
  unfold engine.field.fill_exp_log
  step as ⟨d, hd⟩
  step as ⟨log1, hlog1⟩
  step as ⟨l, hl⟩
  have hl0 : get l 0 = 65535 := by rw [hl 0 (by decide), toPoly_zero, hd.2]
  have hlnz : ∀ a, a ≠ 0 → a < 65536 → get l a < 65535 ∧ pw (get l a) = toPoly a := by
    intro a ha0 ha
    have hne : toPoly a ≠ 0 := by
      intro e; exact ha0 (toPoly_inj a 0 ha (by decide) (by rw [e, toPoly_zero]))
    obtain ⟨j, hj, hpj⟩ := pw_surj _ hne (toPoly_lt a)
    rw [hl a ha, ← hpj, hd.1 j hj]
    exact ⟨hj, rfl⟩
  have hinj : ∀ a b, a < 65536 → b < 65536 → get l a = get l b → a = b := by
    intro a b ha hb e
    by_cases ha0 : a = 0
    · by_cases hb0 : b = 0
      · rw [ha0, hb0]
      · have := (hlnz b hb0 hb).1
        rw [← e, ha0, hl0] at this
        omega
    · by_cases hb0 : b = 0
      · have := (hlnz a ha0 ha).1
        rw [e, hb0, hl0] at this
        omega
      · apply toPoly_inj a b ha hb
        rw [← (hlnz a ha0 ha).2, ← (hlnz b hb0 hb).2, e]
  step with fill_exponentials.spec d l hinj as ⟨r, e, he, hr⟩
  have hexp : ∀ n < 65535, toPoly (get e n) = pw n := by
    intro n hn
    have hj : ofPoly (pw n) < 65536 := ofPoly_lt _
    have htp : toPoly (ofPoly (pw n)) = pw n := toPoly_ofPoly _ (pw_lt n)
    have hj0 : ofPoly (pw n) ≠ 0 := by
      intro e0; rw [e0, toPoly_zero] at htp; exact pw_ne_zero n htp.symm
    have h1 := hlnz _ hj0 hj
    have hlog : get l (ofPoly (pw n)) = n := pw_inj _ _ h1.1 hn (by rw [h1.2, htp])
    have := he _ hj
    rw [hlog] at this
    rw [this, htp]
  constructor
  · intro a h0 h; exact (hlnz a h0 h).1
  · intro a h0 h; exact (hlnz a h0 h).2
  · exact hl0
  · intro n hn
    show toPoly (get r n) = pw n
    rw [hr n]
    by_cases h : n = 65535
    · simp only [h, ite_true]
      rw [hexp 0 (by decide), pw_modulus]; rfl
    · simp only [h, ite_false]
      exact hexp n (by omega)

end
end commonware_verification_reed_solomon.tables
