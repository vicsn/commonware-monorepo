module
public import CommonwareSake.Run
import CommonwareSake.Completion

/-! # The statements about runs are not empty

Proves `handshake_reachable` of `cryptography/src/handshake/sake/formal/claims.rs`: an honest
dial and listen inside their validity windows run, in the four actions of the claim, to two
finishes that agree on the transcript. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract
@[expose] public section

/-- Whether the third and fourth of exactly four events are the two finishes of `dialer` and
`listener` with one transcript. -/
def bothFinished (es : List Event) (dialer listener : Std.U64) : Bool :=
  match es with
  | [_, _, .DialFinished d l a, .ListenFinished l2 d2 b] =>
    decide (d = dialer ∧ l = listener ∧ l2 = listener ∧ d2 = dialer ∧ a = b)
  | _ => false

theorem both_finished_ok (w : Trace) (dialer listener : Std.U64) :
    formal.claims.terms.both_finished w dialer listener =
      RustM.ok (bothFinished (rep w).events dialer listener) := by
  unfold formal.claims.terms.both_finished
  have hrep : (rep w).events = w.events.val := rfl
  rw [hrep]
  rcases hl : w.events.val with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, r⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.nil =>
    have hlen : alloc.vec.Vec.len w.events = 4#usize := by
      apply UScalar.eq_of_val_eq; simp [hl]
    simp only [bind_ok, hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      vec_index_ok w.events 2#usize (by simp [hl]), vec_index_ok w.events 3#usize (by simp [hl])]
    simp only [hl]
    have h2 : (2#usize).val = 2 := rfl
    have h3 : (3#usize).val = 3 := rfl
    simp only [h2, h3, List.getElem_cons_succ, List.getElem_cons_zero]
    cases e2 <;> cases e3 <;> simp [bothFinished]
  all_goals
    simp [bothFinished, hl]

theorem handshake_reachable_true (input : formal.claims.inputs.HandshakeReachable) :
    formal.claims.handshake_reachable input = RustM.ok true := by
  obtain ⟨ns, early, dialer, listener, dialerNow, dialerStart, dialerEnd, listenerNow, listenerStart, listenerEnd⟩ := input
  simp only [formal.claims.handshake_reachable, formal.claims.terms.within]
  by_cases hl : listenerStart.val ≤ dialerNow.val ∧ dialerNow.val < listenerEnd.val
  · by_cases hd : dialerStart.val ≤ listenerNow.val ∧ listenerNow.val < dialerEnd.val
    · have hl' : inside ⟨listenerStart, listenerEnd⟩ dialerNow := by
        unfold inside; simp [hl.1, hl.2]
      have hd' : inside ⟨dialerStart, dialerEnd⟩ listenerNow := by
        unfold inside; simp [hd.1, hd.2]
      have e1 : listenerStart ≤ dialerNow := by scalar_tac
      have e2 : dialerNow < listenerEnd := by scalar_tac
      have e3 : dialerStart ≤ listenerNow := by scalar_tac
      have e4 : listenerNow < dialerEnd := by scalar_tac
      simp only [e1, e2, e3, e4, ↓reduceIte, decide_true, lift, bind_ok]
      obtain ⟨w, hw, hrep⟩ := execute_ok (Array.to_slice (Array.make 4#usize [
        Action.Dial ⟨dialer, listener, ns, early, dialerNow, dialerStart, dialerEnd⟩,
        Action.Listen ⟨listener, dialer, ns, early, listenerNow, listenerStart, listenerEnd,
          ⟨dialerNow, .Known 0#usize, .Known 1#usize⟩⟩,
        Action.FinishDial 0#usize ⟨listenerNow, .Known 2#usize, .Known 3#usize, .Known 4#usize⟩,
        Action.FinishListen 1#usize (.Known 5#usize)]))
        (by
          simp [Array.to_slice]
          scalar_tac)
      rw [hw, bind_ok, both_finished_ok, hrep]
      cases early <;>
        simp [prun, pstep, pdial, plisten, pfinishDial, pfinishListen, psend, empty, listenStart,
          pderiveSyn, pderiveSynAck, pderive, fields,
          hl', hd', verifies, listenOpening, dialSigned, dialKept, dialEnd, dialSignedBack,
          dialSecret, listenSigned, listenSecret, listenEnd, dh_comm, bothFinished, lowOrder]
    · simp [hd]
  · simp [hl]

end
end commonware_verification_sake.formal
