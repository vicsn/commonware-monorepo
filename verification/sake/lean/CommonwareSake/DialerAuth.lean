module
public import CommonwareSake.Invariant
public import CommonwareSake.Witness
import CommonwareSake.Completion

/-! # Dialer authentication

Proves `dialer_authentication` of `cryptography/src/handshake/sake/formal/claims.rs`. Checked;
nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract
@[expose] public section

/-- An honest identity verifies only its own signature of the transcript. -/
theorem verifies_ident {q : Std.U64} {t sig : Term} (h : verifies (ident q) t sig = true) :
    sig = .Signature (.Key q) t := by
  cases sig <;> simp [verifies] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- A dialer that finishes, finishes what its listener answered, unless the listener's key
leaked. -/
theorem finish_dial_answered (p : PTrace) (inv : Inv p) (sent : Sent p) (msg : rules.SynAck Term Term Term)
    (hm : Message.SynAck msg ∈ p.network) (d l : Std.U64) (x : Std.Usize) (t : Term)
    (st en : Std.U64) (hs : Session.Dialer d l x t st en ∈ p.sessions) (ack agreed : Term)
    (hr : dialEnd x t (ident l) ⟨st, en⟩ msg = .Ok (ack, agreed)) :
    Event.ListenAnswered l d agreed ∈ p.events ∨ Event.KeyCompromised l ∈ p.events := by
  obtain ⟨rfl, -, hv, -⟩ := dialEnd_ok hr
  have hsig := verifies_ident hv
  have hsafe : Safe p.events msg.sig :=
    inv.safe msg.sig (sent _ hm _ (by simp [fields])) _ (mem_parts_self _)
  obtain ⟨e, ns, now, rfl⟩ := inv.sessions _ hs
  rcases hsafe.2 l _ hsig with c | ⟨e', ns', now', l', x', -, heq⟩ |
      ⟨e', ns', now', d', y, msgL, hans, heq⟩
  · exact .inr c
  · exfalso
    cases e <;> cases e' <;>
      simp [dialSignedBack, dialKept, dialSigned, start, ident] at heq
  · left
    cases e <;> cases e' <;>
      simp [dialSignedBack, dialKept, dialSigned, listenSigned, listenOpening, start, ident]
        at heq
    all_goals
      casesm* _ ∧ _
      subst_vars
      convert hans using 2
      simp [dialSecret, dialSignedBack, dialKept, dialSigned, listenSecret, listenSigned,
        listenOpening, start, ident, *, dh_comm]

/-- Every finish of a dialer has an earlier answer of its listener with its transcript, or an
earlier compromise of the listener's key. -/
def DialAuth (es : List Event) : Prop :=
  ∀ j (hj : j < es.length) d l t, es[j] = .DialFinished d l t →
    ∃ i, ∃ hi : i < j, es[i]'(by omega) = .ListenAnswered l d t ∨
      es[i]'(by omega) = .KeyCompromised l

/-- An action appends events, and a finish of a dialer that it appends has its witness among
the events before it. -/
theorem step_events (p : PTrace) (inv : Inv p) (sent : Sent p) (a : Action) :
    ∃ new, (pstep p a).events = p.events ++ new ∧ ∀ d l t, .DialFinished d l t ∈ new →
      Event.ListenAnswered l d t ∈ p.events ∨ Event.KeyCompromised l ∈ p.events := by
  cases a with
  | FinishDial s h =>
    simp only [pstep, pfinishDial]
    split_ifs
    · exact ⟨[], by simp, by simp⟩
    split
    · rename_i msg d l x t st en hm hs
      split
      · rename_i ack agreed hr
        refine ⟨[.DialFinished d l agreed], rfl, fun d' l' t' h => ?_⟩
        simp only [List.mem_singleton, Event.DialFinished.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        rw [h1, h2, h3]
        exact finish_dial_answered p inv sent msg (List.mem_of_getElem? hm) d l x t st en
          (List.mem_of_getElem? hs) ack agreed hr
      · exact ⟨[], by simp, by simp⟩
    · exact ⟨[], by simp, by simp⟩
  | _ =>
    simp only [pstep, pcompromise, pdial, plisten, pfinishListen, psend]
    repeat' split
    all_goals first
      | (refine ⟨[], ?_, ?_⟩ <;> simp; done)
      | (refine ⟨[_], rfl, ?_⟩; simp)

theorem dial_auth_append (es new : List Event) (h : DialAuth es)
    (hnew : ∀ d l t, .DialFinished d l t ∈ new →
      Event.ListenAnswered l d t ∈ es ∨ Event.KeyCompromised l ∈ es) :
    DialAuth (es ++ new) := by
  intro j hj d l t hjt
  by_cases hlt : j < es.length
  · rw [List.getElem_append_left hlt] at hjt
    obtain ⟨i, hi, hc⟩ := h j hlt d l t hjt
    refine ⟨i, hi, ?_⟩
    rwa [List.getElem_append_left (by omega)]
  · rw [List.getElem_append_right (by omega)] at hjt
    have hm := hnew d l t (hjt ▸ List.getElem_mem _)
    rcases hm with hm | hm <;> obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hm
    · exact ⟨i, by omega, .inl (by rw [List.getElem_append_left hi]; exact hie)⟩
    · exact ⟨i, by omega, .inr (by rw [List.getElem_append_left hi]; exact hie)⟩

theorem dial_auth_prun (l : List Action) : DialAuth (prun l).events := by
  induction l using List.reverseRecOn with
  | nil => intro j hj; simp [prun, empty] at hj
  | append_singleton l a ih =>
    rw [prun_snoc]
    obtain ⟨new, heq, hnew⟩ := step_events _ (inv_prun l) (sent_prun l) a
    rw [heq]
    exact dial_auth_append _ _ ih hnew

theorem dialer_authentication_true (input : formal.claims.inputs.AtTime) :
    formal.claims.dialer_authentication input = RustM.ok true := by
  obtain ⟨schedule, time⟩ := input
  simp only [formal.claims.dialer_authentication]
  generalize alloc.vec.Vec.deref schedule = actions
  simp only [formal.claims.dialer_authentication, too_long_ok, bind_ok]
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
    | DialFinished d l t =>
      simp only [bind_ok, clone_ok, witnessed_answered_ok]
      have hev' : (alloc.vec.Vec.deref w.events).val = (prun actions.val).events := by
        simp [hev]
      obtain ⟨i, hi, hc⟩ := dial_auth_prun actions.val time.val (hev ▸ ht) d l t
        (by simpa [hev] using he)
      congr 1
      simp only [decide_eq_true_iff]
      refine ⟨i, Nat.zero_le _, hi, by rw [hev']; rw [hev] at ht; omega, ?_⟩
      have hil : i < (prun actions.val).events.length := by rw [hev] at ht; omega
      have hi' : (alloc.vec.Vec.deref w.events).val[i]'(by rw [hev']; exact hil) =
          (prun actions.val).events[i] := by
        simp [hev']
      rw [hi']
      rcases hc with hc | hc <;> rw [hc] <;> simp [satisfiesB]
    | _ => rfl
  · have hge : time ≥ alloc.vec.Vec.len w.events := by scalar_tac
    simp [hge]

end
end commonware_verification_sake.formal
