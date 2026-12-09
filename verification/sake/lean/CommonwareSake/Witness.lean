module
public import CommonwareSake.Run

/-! The search for an earlier event in the statements of `cryptography/src/handshake/sake/formal/claims.rs`.
Checked. `witnessed_ok` says that `witnessed` finds an event in a range that satisfies a witness. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract formal.claims formal.claims.terms
@[expose] public section

/-- Whether an event is what a witness asks for. -/
def satisfiesB (e : Event) (w : Witness) : Bool :=
  match e, w with
  | .ListenAnswered l' d' t', .Answered l d t => decide (l' = l ∧ d' = d ∧ t' = t)
  | .KeyCompromised q, .Answered l _ _ => decide (q = l)
  | .DialStarted d' l' kept, .Started d l t => decide (d' = d ∧ l' = l) && extendsB t kept
  | .KeyCompromised q, .Started d _ _ => decide (q = d)
  | .DialFinished d' l' t', .Finished d l t => decide (d' = d ∧ l' = l ∧ t' = t)
  | .KeyCompromised q, .Finished d _ _ => decide (q = d)
  | .KeyCompromised q, .KeyLeaked p => decide (q = p)
  | .SessionCompromised _ kept, .SessionLeaked t => extendsB t kept
  | _, _ => false

theorem satisfies_ok (e : Event) (w : Witness) :
    formal.claims.terms.satisfies e w = RustM.ok (satisfiesB e w) := by
  cases e <;> cases w <;> simp [formal.claims.terms.satisfies, satisfiesB, extends_ok, Bool.and_assoc]

open Classical in
theorem witnessed_ok (es : Slice Event) (i n : Std.Usize) (q : Witness) :
    formal.claims.terms.witnessed es i n q =
      RustM.ok (decide (∃ j, i.val ≤ j ∧ j < n.val ∧ ∃ h : j < es.val.length,
        satisfiesB es.val[j] q = true)) := by
  generalize hk : es.val.length - i.val = k
  induction k generalizing i with
  | zero =>
    rw [formal.claims.terms.witnessed]
    by_cases hn : i ≥ n
    · simp only [hn, ↓reduceIte]
      congr 1; symm; simp only [decide_eq_false_iff_not]; rintro ⟨j, h1, h2, -⟩; scalar_tac
    · have hge : i ≥ Slice.len es := by scalar_tac
      simp only [hn, ↓reduceIte, hge]
      congr 1; symm; simp only [decide_eq_false_iff_not]; rintro ⟨j, h1, -, h3, -⟩; omega
  | succ k ih =>
    rw [formal.claims.terms.witnessed]
    by_cases hn : i ≥ n
    · simp only [hn, ↓reduceIte]
      congr 1; symm; simp only [decide_eq_false_iff_not]; rintro ⟨j, h1, h2, -⟩; scalar_tac
    · have hlt : ¬ i ≥ Slice.len es := by scalar_tac
      have hi : i.val < es.val.length := by omega
      obtain ⟨j, hj, hjv⟩ := add_one_ok i (by have := es.property; scalar_tac)
      simp only [hn, ↓reduceIte, hlt, slice_index_ok _ _ hi, bind_ok, satisfies_ok, hj,
        ih j (by omega)]
      by_cases ha : satisfiesB es.val[i.val] q = true
      · simp only [ha, ↓reduceIte]
        congr 1; symm; simp only [decide_eq_true_iff]
        exact ⟨i.val, le_refl _, by scalar_tac, hi, ha⟩
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        congr 1; simp only [decide_eq_decide]
        constructor
        · rintro ⟨m, h1, h2, h3, h4⟩; exact ⟨m, by omega, h2, h3, h4⟩
        · rintro ⟨m, h1, h2, h3, h4⟩
          refine ⟨m, ?_, h2, h3, h4⟩
          rcases Nat.lt_or_ge i.val m with h | h
          · omega
          · have : m = i.val := by omega
            subst this; exact absurd h4 ha

end
end commonware_verification_sake.formal
