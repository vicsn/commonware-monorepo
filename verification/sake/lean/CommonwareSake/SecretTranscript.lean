module
public import CommonwareSake.Secrecy

/-! # Secrecy of the transcript, with forward secrecy

The claims `dialer_secrecy` and
`listener_secrecy` of `cryptography/src/handshake/sake/formal/claims.rs` return true on every input:
no recipe over what the attacker knows computes a finished transcript, unless the peer's key
leaked before the finish or a session that the transcript extends was compromised. Checked;
nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract formal.claims formal.claims.terms
@[expose] public section

/-- `computes` says whether the recipe computes the transcript from the known terms. -/
theorem computes_ok (k : Slice Term) (r : Recipe) (t : Term) :
    formal.claims.terms.computes k r t = RustM.ok (decide (pderive k.val r = some t)) := by
  unfold formal.claims.terms.computes
  rw [derive_ok]
  rcases pderive k.val r with _ | t1 <;> simp [eq_ok]

open Classical in
/-- `kept_secret` holds when a key leaked before `time`, a session that the transcript extends
leaked, or the recipe does not compute the transcript from what the attacker knows. -/
theorem kept_secret_ok (w : Trace) (time : Std.Usize) (peer : Std.U64) (t : Term) (r : Recipe) :
    formal.claims.terms.kept_secret w time peer t r = RustM.ok (decide (
      (∃ j, j < time.val ∧ ∃ h : j < w.events.val.length,
        satisfiesB w.events.val[j] (.KeyLeaked peer) = true) ∨
      (∃ j, j < w.events.val.length ∧ ∃ h : j < w.events.val.length,
        satisfiesB w.events.val[j] (.SessionLeaked t) = true) ∨
      pderive w.known.val r ≠ some t)) := by
  unfold formal.claims.terms.kept_secret
  simp only [bind_ok, witnessed_key_leaked_ok, witnessed_session_leaked_ok, clone_ok, computes_ok, deref_val]
  have h0 : (0#usize).val = 0 := rfl
  simp only [h0, Nat.zero_le, true_and, alloc.vec.Vec.len_val]
  split_ifs with hA hB
  · simp_all
  · simp_all
  · simp only [decide_eq_true_eq] at hA hB
    simp only [hA, hB, false_or]
    rcases pderive w.known.val r with _ | t1
    · simp
    · by_cases ht : t1 = t <;> simp [ht]

/-- What a finish's secrecy amounts to in the events and knowledge of a run. -/
theorem kept_secret_of (w : Trace) (actions : Slice Action) (hrep : rep w = prun actions.val)
    (time : Std.Usize) (peer : Std.U64) (t : Term) (r : Recipe)
    (h : pderive (prun actions.val).known r = some t →
      (∃ i, i < time.val ∧ ∃ h : i < (prun actions.val).events.length,
        (prun actions.val).events[i] = .KeyCompromised peer) ∨
      SessionLeaked (prun actions.val).events t) :
    formal.claims.terms.kept_secret w time peer t r = RustM.ok true := by
  have hev : w.events.val = (prun actions.val).events := by rw [← hrep]; rfl
  have hkn : w.known.val = (prun actions.val).known := by rw [← hrep]; rfl
  rw [kept_secret_ok]
  congr 1
  simp only [decide_eq_true_eq]
  by_cases hd : pderive w.known.val r = some t
  · rw [hkn] at hd
    rcases h hd with ⟨i, hi, hi', hc⟩ | ⟨o, kept, hm, hx⟩
    · exact .inl ⟨i, hi, by rw [hev]; exact hi', by simp [hev, hc, satisfiesB]⟩
    · obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hm
      exact .inr (.inl ⟨j, by rw [hev]; exact hj, by rw [hev]; exact hj,
        by simp [hev, hje, satisfiesB, hx]⟩)
  · exact .inr (.inr hd)

theorem dialer_secrecy_true (input : formal.claims.inputs.Secrecy) :
    formal.claims.dialer_secrecy input = RustM.ok true := by
  obtain ⟨schedule, time, r⟩ := input
  simp only [formal.claims.dialer_secrecy]
  generalize alloc.vec.Vec.deref schedule = actions
  simp only [formal.claims.dialer_secrecy, too_long_ok, bind_ok]
  by_cases hl : Usize.max / 3 < actions.val.length
  · simp [hl]
  obtain ⟨w, hw, hrep⟩ := execute_ok actions (by omega)
  have hev : w.events.val = (prun actions.val).events := by rw [← hrep]; rfl
  simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte, hw, bind_ok]
  by_cases ht : time.val < w.events.val.length
  · have hge : ¬ time ≥ alloc.vec.Vec.len w.events := by scalar_tac
    simp only [hge, ↓reduceIte, bind_ok, vec_index_ok _ _ ht]
    generalize he : w.events.val[time.val] = e
    cases e with
    | DialFinished d lis t =>
      refine kept_secret_of w actions hrep time lis t r fun hd => ?_
      rcases dialer_secret_prun actions.val (by omega) time.val (hev ▸ ht) d lis t
        (by simpa [hev] using he) r hd with ⟨i, hi, hc⟩ | hs
      · exact .inl ⟨i, hi, _, hc⟩
      · exact .inr hs
    | _ => rfl
  · have hge : time ≥ alloc.vec.Vec.len w.events := by scalar_tac
    simp [hge]

theorem listener_secrecy_true (input : formal.claims.inputs.Secrecy) :
    formal.claims.listener_secrecy input = RustM.ok true := by
  obtain ⟨schedule, time, r⟩ := input
  simp only [formal.claims.listener_secrecy]
  generalize alloc.vec.Vec.deref schedule = actions
  simp only [formal.claims.listener_secrecy, too_long_ok, bind_ok]
  by_cases hl : Usize.max / 3 < actions.val.length
  · simp [hl]
  obtain ⟨w, hw, hrep⟩ := execute_ok actions (by omega)
  have hev : w.events.val = (prun actions.val).events := by rw [← hrep]; rfl
  simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte, hw, bind_ok]
  by_cases ht : time.val < w.events.val.length
  · have hge : ¬ time ≥ alloc.vec.Vec.len w.events := by scalar_tac
    simp only [hge, ↓reduceIte, bind_ok, vec_index_ok _ _ ht]
    generalize he : w.events.val[time.val] = e
    cases e with
    | ListenFinished lis d t =>
      refine kept_secret_of w actions hrep time d t r fun hd => ?_
      rcases listener_secret_prun actions.val (by omega) time.val (hev ▸ ht) lis d t
        (by simpa [hev] using he) r hd with ⟨i, hi, hc⟩ | hs
      · exact .inl ⟨i, hi, _, hc⟩
      · exact .inr hs
    | _ => rfl
  · have hge : time ≥ alloc.vec.Vec.len w.events := by scalar_tac
    simp [hge]

end
end commonware_verification_sake.formal
