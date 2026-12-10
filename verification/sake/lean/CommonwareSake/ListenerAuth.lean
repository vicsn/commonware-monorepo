module
public import CommonwareSake.DialerAuth

/-! # Listener authentication

The claim `listener_authentication` of `cryptography/src/handshake/sake/formal/claims.rs`
returns true on every run. Every finish of a listener has an earlier start of its dialer whose
kept transcript the finished one extends, or an earlier compromise of the dialer's key. Checked;
nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract formal.claims formal.claims.terms
@[expose] public section

/-- What a listener's session rests on: its dialer started with it and kept a transcript that
the session's extends, or the dialer's key leaked. -/
def Started (es : List Event) (l d : Std.U64) (t : Term) : Prop :=
  Event.KeyCompromised d ∈ es ∨ ∃ kept, Event.DialStarted d l kept ∈ es ∧ extendsB t kept = true

theorem Started.mono {es es' : List Event} (h : ∀ e ∈ es, e ∈ es') {l d : Std.U64} {t : Term}
    (hs : Started es l d t) : Started es' l d t := by
  rcases hs with c | ⟨kept, hk, he⟩
  · exact .inl (h _ c)
  · exact .inr ⟨kept, h _ hk, he⟩

/-- Every listener's session rests on a start of its dialer. -/
def ListenersStarted (p : PTrace) : Prop :=
  ∀ l d t, Session.Listener l d t ∈ p.sessions → Started p.events l d t

/-- A listener that answers, answers a dialer that started with it, unless the dialer's key
leaked. -/
theorem listen_started (p : PTrace) (inv : Inv p) (sent : Sent p) (msg : rules.Syn Term Term)
    (hm : Message.Syn msg ∈ p.network) (e : Bool) (ns now : Std.U64) (w : rules.Window)
    (l d : Std.U64) (y : Std.Usize) (agreed : Term) (a : rules.SynAck Term Term Term)
    (hr : listenStart e (start ns e) now w l (ident d) y msg = .Ok (agreed, a)) :
    Started p.events l d agreed := by
  obtain ⟨rfl, -, hv⟩ := listenStart_ok hr
  have hsig := verifies_ident hv
  have hsafe : Safe p.events msg.sig :=
    inv.safe msg.sig (sent _ hm _ (by simp [fields])) _ (mem_parts_self _)
  rcases hsafe.2 d _ hsig with c | ⟨e', ns', now', l', x', hst, heq⟩ |
      ⟨e', ns', now', d', y', msgL, -, heq⟩
  · exact .inl c
  · right
    cases e <;> cases e' <;>
      simp [listenOpening, dialSigned, start, ident] at heq
    all_goals
      casesm* _ ∧ _
      subst_vars
      refine ⟨_, hst, ?_⟩
      simp only [listenSecret, listenSigned, listenOpening, dialKept, dialSigned, ident, *]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact extendsB_commit _ (extendsB_commit _ (extendsB_commit _ (extendsB_self _)))
  · exfalso
    cases e <;> cases e' <;>
      simp [listenOpening, listenSigned, start, ident] at heq

theorem listenEnd_some {t c agreed : Term} (h : listenEnd t c = .some agreed) : agreed = t := by
  unfold listenEnd at h; split_ifs at h; simpa using h.symm

/-- A listener's session after an action was there before, or the action is a listener's first
step that accepted. -/
theorem listener_session_step (p : PTrace) (a : Action) (l d : Std.U64) (t : Term)
    (h : Session.Listener l d t ∈ (pstep p a).sessions) :
    Session.Listener l d t ∈ p.sessions ∨ ∃ msg e ns now w y a',
      Message.Syn msg ∈ p.network ∧
      listenStart e (start ns e) now w l (ident d) y msg = .Ok (t, a') := by
  cases a with
  | Listen a =>
    obtain ⟨l', d', ns, e, now, st, en, syn⟩ := a
    simp only [pstep, plisten, psend] at h
    split at h
    · rename_i msg hm
      split at h
      · rename_i agreed a' hr
        simp only [List.mem_append, List.mem_singleton, Session.Listener.injEq] at h
        rcases h with h | ⟨rfl, rfl, rfl⟩
        · exact .inl h
        · exact .inr ⟨msg, e, ns, now, _, _, a', List.mem_of_getElem? hm, hr⟩
      · exact .inl h
    · exact .inl h
  | Dial =>
    simp only [pstep, pdial, psend, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h
    exact .inl h
  | _ =>
    simp only [pstep, pcompromise, pfinishDial, pfinishListen] at h
    repeat' split at h
    all_goals exact .inl h

/-- Every action keeps every listener's session resting on a start of its dialer. -/
theorem listeners_step (p : PTrace) (inv : Inv p) (sent : Sent p) (hls : ListenersStarted p) (a : Action) :
    ListenersStarted (pstep p a) := by
  intro l d t h
  obtain ⟨new, hev, -⟩ := step_events p inv sent a
  have mono : ∀ e ∈ p.events, e ∈ (pstep p a).events := by intro e he; simp [hev, he]
  rcases listener_session_step p a l d t h with h | ⟨msg, e, ns, now, w, y, a', hm, hr⟩
  · exact (hls l d t h).mono mono
  · exact (listen_started p inv sent msg hm e ns now w l d y t a' hr).mono mono

/-- A finish of a listener that an action appends rests on a start of its dialer before it. -/
theorem listen_finish_step (p : PTrace) (hls : ListenersStarted p) (a : Action) :
    ∃ new, (pstep p a).events = p.events ++ new ∧
      ∀ l d t, .ListenFinished l d t ∈ new → Started p.events l d t := by
  cases a with
  | FinishListen s h =>
    simp only [pstep, pfinishListen]
    split_ifs
    · exact ⟨[], by simp, by simp⟩
    split
    · rename_i c l d t hm hs
      split
      · rename_i agreed hr
        refine ⟨_, rfl, fun l' d' t' h' => ?_⟩
        simp only [List.mem_singleton, Event.ListenFinished.injEq] at h'
        obtain ⟨h1, h2, h3⟩ := h'
        rw [h1, h2, h3, listenEnd_some hr]
        exact hls _ _ _ (List.mem_of_getElem? hs)
      · exact ⟨[], by simp, by simp⟩
    · exact ⟨[], by simp, by simp⟩
  | _ =>
    simp only [pstep, pcompromise, pdial, plisten, pfinishDial, psend]
    repeat' split
    all_goals first
      | (refine ⟨[], ?_, ?_⟩ <;> simp; done)
      | (refine ⟨[_], rfl, ?_⟩; simp)

theorem listeners_prun (l : List Action) : ListenersStarted (prun l) := by
  induction l using List.reverseRecOn with
  | nil => intro l d t h; simp [prun, empty] at h
  | append_singleton l a ih =>
    rw [prun_snoc]
    exact listeners_step _ (inv_prun l) (sent_prun l) ih a

/-- Every finish of a listener has an earlier start of its dialer whose kept transcript the
finished one extends, or an earlier compromise of the dialer's key. -/
def ListenAuth (es : List Event) : Prop :=
  ∀ j (hj : j < es.length) l d t, es[j] = .ListenFinished l d t →
    ∃ i, ∃ hi : i < j, satisfiesB (es[i]'(by omega)) (.Started d l t) = true

theorem listen_auth_prun (l : List Action) : ListenAuth (prun l).events := by
  induction l using List.reverseRecOn with
  | nil => intro j hj; simp [prun, empty] at hj
  | append_singleton l a ih =>
    rw [prun_snoc]
    obtain ⟨new, heq, hnew⟩ := listen_finish_step _ (listeners_prun l) a
    rw [heq]
    intro j hj l' d t hjt
    by_cases hlt : j < (prun l).events.length
    · rw [List.getElem_append_left hlt] at hjt
      obtain ⟨i, hi, hc⟩ := ih j hlt l' d t hjt
      exact ⟨i, hi, by rwa [List.getElem_append_left (by omega)]⟩
    · rw [List.getElem_append_right (by omega)] at hjt
      rcases hnew l' d t (hjt ▸ List.getElem_mem _) with hm | ⟨kept, hm, hk⟩
      · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hm
        exact ⟨i, by omega, by rw [List.getElem_append_left hi, hie]; simp [satisfiesB]⟩
      · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hm
        exact ⟨i, by omega, by rw [List.getElem_append_left hi, hie]; simp [satisfiesB, hk]⟩

theorem listener_authentication_true (input : formal.claims.inputs.AtTime) :
    formal.claims.listener_authentication input = RustM.ok true := by
  obtain ⟨schedule, time⟩ := input
  simp only [formal.claims.listener_authentication]
  generalize alloc.vec.Vec.deref schedule = actions
  simp only [formal.claims.listener_authentication, too_long_ok, bind_ok]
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
    | ListenFinished l d t =>
      simp only [bind_ok, clone_ok, witnessed_started_ok]
      have hev' : (alloc.vec.Vec.deref w.events).val = (prun actions.val).events := by
        simp [hev]
      obtain ⟨i, hi, hc⟩ := listen_auth_prun actions.val time.val (hev ▸ ht) l d t
        (by simpa [hev] using he)
      congr 1
      simp only [decide_eq_true_iff]
      refine ⟨i, Nat.zero_le _, hi, by rw [hev']; rw [hev] at ht; omega, ?_⟩
      have hil : i < (prun actions.val).events.length := by rw [hev] at ht; omega
      have hi' : (alloc.vec.Vec.deref w.events).val[i]'(by rw [hev']; exact hil) =
          (prun actions.val).events[i] := by
        simp [hev']
      rw [hi']
      exact hc
    | _ => rfl
  · have hge : time ≥ alloc.vec.Vec.len w.events := by scalar_tac
    simp [hge]

end
end commonware_verification_sake.formal
