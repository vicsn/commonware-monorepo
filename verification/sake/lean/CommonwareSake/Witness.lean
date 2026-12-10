module
public import CommonwareSake.Run

/-! The search for an earlier event in the statements of `cryptography/src/handshake/sake/formal/claims.rs`.
Checked. `witnessed_ok` says that `witnessed` finds an event in a range that satisfies a witness. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract formal.claims formal.claims.terms
@[expose] public section

/-- The witnesses of the claims, the types that implement `Witness`, as one type. -/
inductive PWitness where
  | Answered (l d : Std.U64) (t : Term)
  | Started (d l : Std.U64) (t : Term)
  | Finished (d l : Std.U64) (t : Term)
  | KeyLeaked (p : Std.U64)
  | SessionLeaked (t : Term)

/-- Whether an event is what a witness asks for. -/
def satisfiesB (e : Event) (w : PWitness) : Bool :=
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

open Classical in
open Classical in
theorem witnessed_gen_ok {W : Type _} (inst : formal.claims.terms.Witness W) (q : W)
    (f : Event → Bool) (hf : ∀ e, inst.satisfies q e = RustM.ok (f e))
    (es : Slice Event) (i n : Std.Usize) :
    formal.claims.terms.witnessed inst es i n q =
      RustM.ok (decide (∃ j, i.val ≤ j ∧ j < n.val ∧ ∃ h : j < es.val.length,
        f es.val[j] = true)) := by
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
      simp only [hn, ↓reduceIte, hlt, slice_index_ok _ _ hi, bind_ok, hf, hj,
        ih j (by omega)]
      by_cases ha : f es.val[i.val] = true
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

/-! Each witness of the claims: `witnessed` finds an event that `satisfiesB` accepts. -/

open Classical in
theorem witnessed_answered_ok (es : Slice Event) (i n : Std.Usize) (l d : Std.U64) (t : Term) :
    witnessed Answered.Insts.Commonware_verification_sakeFormalClaimsTermsWitness es i n ⟨l, d, t⟩ =
      RustM.ok (decide (∃ j, i.val ≤ j ∧ j < n.val ∧ ∃ h : j < es.val.length,
        satisfiesB es.val[j] (.Answered l d t) = true)) :=
  witnessed_gen_ok _ _ (fun e => satisfiesB e (.Answered l d t)) (fun e => by
    cases e <;> simp [Answered.Insts.Commonware_verification_sakeFormalClaimsTermsWitness.satisfies,
      satisfiesB]) es i n

open Classical in
theorem witnessed_started_ok (es : Slice Event) (i n : Std.Usize) (d l : Std.U64) (t : Term) :
    witnessed Started.Insts.Commonware_verification_sakeFormalClaimsTermsWitness es i n ⟨d, l, t⟩ =
      RustM.ok (decide (∃ j, i.val ≤ j ∧ j < n.val ∧ ∃ h : j < es.val.length,
        satisfiesB es.val[j] (.Started d l t) = true)) :=
  witnessed_gen_ok _ _ (fun e => satisfiesB e (.Started d l t)) (fun e => by
    cases e <;> simp [Started.Insts.Commonware_verification_sakeFormalClaimsTermsWitness.satisfies,
      satisfiesB, extends_ok, Bool.and_assoc]) es i n

open Classical in
theorem witnessed_finished_ok (es : Slice Event) (i n : Std.Usize) (d l : Std.U64) (t : Term) :
    witnessed Finished.Insts.Commonware_verification_sakeFormalClaimsTermsWitness es i n ⟨d, l, t⟩ =
      RustM.ok (decide (∃ j, i.val ≤ j ∧ j < n.val ∧ ∃ h : j < es.val.length,
        satisfiesB es.val[j] (.Finished d l t) = true)) :=
  witnessed_gen_ok _ _ (fun e => satisfiesB e (.Finished d l t)) (fun e => by
    cases e <;> simp [Finished.Insts.Commonware_verification_sakeFormalClaimsTermsWitness.satisfies,
      satisfiesB]) es i n

open Classical in
theorem witnessed_key_leaked_ok (es : Slice Event) (i n : Std.Usize) (p : Std.U64) :
    witnessed KeyLeaked.Insts.Commonware_verification_sakeFormalClaimsTermsWitness es i n ⟨p⟩ =
      RustM.ok (decide (∃ j, i.val ≤ j ∧ j < n.val ∧ ∃ h : j < es.val.length,
        satisfiesB es.val[j] (.KeyLeaked p) = true)) :=
  witnessed_gen_ok _ _ (fun e => satisfiesB e (.KeyLeaked p)) (fun e => by
    cases e <;> simp [KeyLeaked.Insts.Commonware_verification_sakeFormalClaimsTermsWitness.satisfies,
      satisfiesB]) es i n

open Classical in
theorem witnessed_session_leaked_ok (es : Slice Event) (i n : Std.Usize) (t : Term) :
    witnessed SessionLeaked.Insts.Commonware_verification_sakeFormalClaimsTermsWitness es i n ⟨t⟩ =
      RustM.ok (decide (∃ j, i.val ≤ j ∧ j < n.val ∧ ∃ h : j < es.val.length,
        satisfiesB es.val[j] (.SessionLeaked t) = true)) :=
  witnessed_gen_ok _ _ (fun e => satisfiesB e (.SessionLeaked t)) (fun e => by
    cases e <;> simp [SessionLeaked.Insts.Commonware_verification_sakeFormalClaimsTermsWitness.satisfies,
      satisfiesB, extends_ok]) es i n

end
end commonware_verification_sake.formal
