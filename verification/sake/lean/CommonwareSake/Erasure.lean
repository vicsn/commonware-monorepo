module
public import CommonwareSake.Agreement

/-! # Erasure

The claim `erasure` of `cryptography/src/handshake/sake/formal/claims.rs` returns true on
every input. A session is compromised only before its last step takes it, so once both peers
finished, nothing that the attacker learns later reveals their transcript. Checked; nothing here
is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract formal.claims formal.claims.terms
@[expose] public section

/-- What a session keeps: a dialer's kept transcript, a listener's secret transcript. -/
def keptOf : Session → Term
  | .Dialer _ _ _ kept _ _ => kept
  | .Listener _ _ t => t

/-- Whether a finish was logged by the session that keeps `k`. -/
def FinishOf (k : Term) : Event → Prop
  | .DialFinished _ _ t => ∃ x msg, t = dialSecret x k msg
  | .ListenFinished _ _ t => t = k
  | _ => False

/-- Each compromise names what a listed session keeps, and comes before that session's finish. -/
structure Erased (p : PTrace) : Prop where
  /-- A compromise names what a listed session keeps. -/
  owned : ∀ o k, Event.SessionCompromised o k ∈ p.events → ∃ q ∈ p.sessions, keptOf q = k
  /-- A compromise comes before the finish of the session that it names. -/
  before : ∀ c j (hc : c < p.events.length) (hj : j < p.events.length) o k,
    p.events[c] = .SessionCompromised o k → FinishOf k p.events[j] → c < j

theorem listenSecret_ne_dialKept {e e' : Bool} {t t' : Term} {now now' l d' : Std.U64}
    {d l' : Term} {y x : Std.Usize} {msg : rules.Syn Term Term} :
    listenSecret e t now l d y msg ≠ dialKept e' t' now' d' l' x := by
  intro h
  cases e' <;> simp [listenSecret, dialKept, dialSigned] at h
  all_goals (unfold dh at h; split at h <;> (try split at h) <;> simp at h)

/-- A session that is not taken yet is not the one that logged an earlier finish. -/
theorem no_finish_of (l : List Action) (hl : l.length ≤ Usize.max) (s : Std.Usize)
    (hnot : s ∉ (prun l).finished) (q : Session) (hq : (prun l).sessions[s.val]? = some q) :
    ∀ e ∈ (prun l).events, ¬ FinishOf (keptOf q) e := by
  have inv := inv_prun l
  have sinv := sinv_prun l hl
  have hk := taken_prun l
  have bound : ∀ (s : Std.Usize) q, (prun l).sessions[s.val]? = some q →
      ∃ hs : s.val < (prun l).sessions.length, (prun l).sessions[s.val] = q := by
    intro s q h
    have hs : s.val < (prun l).sessions.length := by
      by_contra hc; simp [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at h
    exact ⟨hs, by simpa [List.getElem?_eq_getElem hs] using h⟩
  obtain ⟨hs, hes⟩ := bound s q hq
  have hqm : q ∈ (prun l).sessions := hes ▸ List.getElem_mem hs
  intro e he hf
  cases e with
  | DialFinished d l' t =>
    obtain ⟨x, msg, ht⟩ := hf
    obtain ⟨s', hm', x', kept', st', en', msg', hss', ht'⟩ := hk.dial _ _ _ he
    have hkept := dialSecret_kept (ht.symm.trans ht')
    obtain ⟨hs', hes'⟩ := bound s' _ hss'
    obtain ⟨e2, ns2, now2, hk2⟩ := inv.sessions (.Dialer d l' x' kept' st' en')
      (by rw [← hes']; exact List.getElem_mem hs')
    cases q with
    | Dialer d1 l1 x1 kept1 st1 en1 =>
      obtain ⟨e1, ns1, now1, hk1⟩ := inv.sessions _ hqm
      simp only [keptOf] at hkept
      rw [hk1, hk2] at hkept
      have hx := dialKept_fresh hkept
      have : s = s' := UScalar.eq_of_val_eq (sinv.unique _ _ hs hs' x1
        (by rw [hes]; rfl) (by rw [hes', ← hx]; rfl))
      exact hnot (this ▸ hm')
    | Listener l1 d1 t1 =>
      obtain ⟨e1, ns1, now1, y1, msg1, rfl⟩ := inv.sessions _ hqm
      simp only [keptOf] at hkept
      rw [hk2] at hkept
      exact listenSecret_ne_dialKept hkept
  | ListenFinished l' d t =>
    simp only [FinishOf] at hf
    obtain ⟨s', hm', hss'⟩ := hk.listen _ _ _ he
    obtain ⟨hs', hes'⟩ := bound s' _ hss'
    obtain ⟨e2, ns2, now2, y2, msg2, ht2⟩ := inv.sessions (.Listener l' d t)
      (by rw [← hes']; exact List.getElem_mem hs')
    cases q with
    | Dialer d1 l1 x1 kept1 st1 en1 =>
      obtain ⟨e1, ns1, now1, hk1⟩ := inv.sessions _ hqm
      simp only [keptOf] at hf
      rw [hf, hk1] at ht2
      exact listenSecret_ne_dialKept ht2.symm
    | Listener l1 d1 t1 =>
      obtain ⟨e1, ns1, now1, y1, msg1, ht1⟩ := inv.sessions _ hqm
      simp only [keptOf] at hf
      have hy : y1 = y2 := listenSecret_fresh (ht1.symm.trans (hf ▸ ht2))
      have : s = s' := UScalar.eq_of_val_eq (sinv.unique _ _ hs hs' y1
        (by rw [hes]; exact ⟨e1, ns1, now1, msg1, ht1⟩)
        (by rw [hes', hy]; exact ⟨e2, ns2, now2, msg2, ht2⟩))
      exact hnot (this ▸ hm')
  | _ => exact hf

/-- An action appends at most one event, and a compromise that it appends names what an untaken
session keeps. -/
theorem compromise_step (p : PTrace) (a : Action) :
    ∃ new, (pstep p a).events = p.events ++ new ∧ new.length ≤ 1 ∧
      ∀ o k, .SessionCompromised o k ∈ new → ∃ s : Std.Usize, ∃ q, s ∉ p.finished ∧
        p.sessions[s.val]? = some q ∧ keptOf q = k := by
  cases a with
  | CompromiseSession s =>
    simp only [pstep, pcompromise]
    split_ifs with hf
    · exact ⟨[], by simp, by simp, by simp⟩
    split
    · rename_i d l x t st en hs
      refine ⟨_, rfl, by simp, fun o k h => ?_⟩
      simp only [List.mem_singleton, Event.SessionCompromised.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨s, _, hf, hs, rfl⟩
    · rename_i l d t hs
      refine ⟨_, rfl, by simp, fun o k h => ?_⟩
      simp only [List.mem_singleton, Event.SessionCompromised.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨s, _, hf, hs, rfl⟩
    · exact ⟨[], by simp, by simp, by simp⟩
  | _ =>
    simp only [pstep, pdial, plisten, pfinishDial, pfinishListen, psend]
    repeat' split
    all_goals first
      | (refine ⟨[], ?_, ?_, ?_⟩ <;> simp; done)
      | (refine ⟨[_], rfl, ?_, ?_⟩ <;> simp)

theorem erased_prun (l : List Action) (hl : l.length ≤ Usize.max) : Erased (prun l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨by simp [prun, empty], fun c j hc => by simp [prun, empty] at hc⟩
  | append_singleton l a ih =>
    simp only [List.length_append, List.length_singleton] at hl
    have ih := ih (by omega)
    rw [prun_snoc]
    obtain ⟨new, heq, hlen, hnew⟩ := compromise_step (prun l) a
    have hses := sessions_prefix (prun l) a
    refine ⟨fun o k h => ?_, fun c j hc hj o k h1 h2 => ?_⟩
    · rw [heq, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨q, hq, hk⟩ := ih.owned o k h
        obtain ⟨c, hc⟩ := hses
        exact ⟨q, by rw [← hc]; simp [hq], hk⟩
      · obtain ⟨s, q, -, hq, hk⟩ := hnew o k h
        obtain ⟨c, hc⟩ := hses
        exact ⟨q, by rw [← hc]; simp [List.mem_of_getElem? hq], hk⟩
    · simp only [heq, List.length_append] at hc hj
      simp only [heq] at h1 h2
      by_cases hc' : c < (prun l).events.length
      · rw [List.getElem_append_left hc'] at h1
        by_cases hj' : j < (prun l).events.length
        · rw [List.getElem_append_left hj'] at h2
          exact ih.before c j hc' hj' o k h1 h2
        · omega
      · rw [List.getElem_append_right (by omega)] at h1
        obtain ⟨s, q, hf, hq, rfl⟩ := hnew o _ (h1 ▸ List.getElem_mem _)
        by_cases hj' : j < (prun l).events.length
        · rw [List.getElem_append_left hj'] at h2
          exact absurd h2 (no_finish_of l (by omega) s hf q hq _ (List.getElem_mem _))
        · exfalso
          have : c = j := by omega
          subst this
          rw [List.getElem_append_right (by omega)] at h2
          rw [h1] at h2
          exact h2

theorem dial_prefix {e e' : Bool} {ns ns' now now' d d' l l' : Std.U64} {x x0 z : Std.Usize}
    {msg : rules.SynAck Term Term Term}
    (h : extendsB (dialSecret z (dialKept e (start ns e) now d (ident l) x0) msg)
      (dialKept e' (start ns' e') now' d' (ident l') x) = true) :
    dialKept e' (start ns' e') now' d' (ident l') x =
      dialKept e (start ns e) now d (ident l) x0 := by
  cases e <;> cases e' <;>
    simp [extendsB, dialSecret, dialSignedBack, dialKept, dialSigned, start, ident] at h ⊢
  all_goals
    casesm* _ ∧ _
    subst_vars
    simp_all

theorem listen_prefix {e e' : Bool} {ns ns' now now' l l' d d' : Std.U64} {y y' : Std.Usize}
    {msg msg' : rules.Syn Term Term}
    (h : extendsB (listenSecret e (start ns e) now l (ident d) y msg)
      (listenSecret e' (start ns' e') now' l' (ident d') y' msg') = true) :
    listenSecret e' (start ns' e') now' l' (ident d') y' msg' =
      listenSecret e (start ns e) now l (ident d) y msg := by
  cases e <;> cases e' <;>
    simp [extendsB, listenSecret, listenSigned, listenOpening, start, ident] at h ⊢
  all_goals
    casesm* _ ∧ _
    subst_vars
    simp_all

/-- Once a dialer and its listener both finished with one transcript, no recipe computes it,
unless the listener's key leaked before the dialer finished or a session that the transcript
extends was compromised before both finished. -/
theorem erasure_prun (l : List Action) (hl : l.length ≤ Usize.max) (t1 t2 : Nat)
    (h1 : t1 < (prun l).events.length) (h2 : t2 < (prun l).events.length) (d lis : Std.U64)
    (t : Term) (he1 : (prun l).events[t1] = .DialFinished d lis t)
    (he2 : (prun l).events[t2] = .ListenFinished lis d t) (r : Recipe)
    (hr : pderive (prun l).known r = some t) :
    (∃ i, ∃ hi : i < t1, (prun l).events[i]'(by omega) = .KeyCompromised lis) ∨
      ∃ c, c < max t1 t2 ∧ ∃ hc : c < (prun l).events.length, ∃ o k,
        (prun l).events[c] = .SessionCompromised o k ∧ extendsB t k = true := by
  rcases dialer_secret_prun l hl t1 h1 d lis t he1 r hr with hk | ⟨o, k, hm, hx⟩
  · exact .inl hk
  · right
    have inv := inv_prun l
    have hlk := links_prun l
    have er := erased_prun l hl
    obtain ⟨c, hc, hce⟩ := List.mem_iff_getElem.mp hm
    refine ⟨c, ?_, hc, o, k, hce, hx⟩
    obtain ⟨q, hq, hkq⟩ := er.owned o k hm
    cases q with
    | Dialer d' l' x' kept' st' en' =>
      simp only [keptOf] at hkq; subst hkq
      obtain ⟨x, kept, st, en, msg, hds, rfl⟩ := hlk.dial _ _ _ (he1 ▸ List.getElem_mem _)
      obtain ⟨e, ns, now, hkd⟩ := inv.sessions _ hds
      obtain ⟨e', ns', now', hkq⟩ := inv.sessions _ hq
      rw [hkd, hkq] at hx
      have heq := dial_prefix hx
      rw [← hkq, ← hkd] at heq
      have := er.before c t1 hc h1 o _ hce (by rw [he1]; exact ⟨x, msg, by rw [heq]⟩)
      omega
    | Listener l' d' t' =>
      simp only [keptOf] at hkq; subst hkq
      have hls := hlk.listen _ _ _ (he2 ▸ List.getElem_mem _)
      obtain ⟨e, ns, now, y, msgL, hT⟩ := inv.sessions _ hls
      obtain ⟨e', ns', now', y', msg', hq'⟩ := inv.sessions _ hq
      rw [hT, hq'] at hx
      have heq := listen_prefix hx
      rw [← hq', ← hT] at heq
      have := er.before c t2 hc h2 o _ hce (by rw [he2]; exact heq.symm)
      omega

open Classical in
theorem erasure_true (input : formal.claims.inputs.Erasure) :
    formal.claims.erasure input = RustM.ok true := by
  obtain ⟨schedule, dialed, answered, r⟩ := input
  simp only [formal.claims.erasure]
  generalize alloc.vec.Vec.deref schedule = actions
  simp only [formal.claims.erasure, too_long_ok, bind_ok]
  by_cases hl : Usize.max / 3 < actions.val.length
  · simp [hl]
  obtain ⟨w, hw, hrep⟩ := execute_ok actions (by omega)
  have hev : w.events.val = (prun actions.val).events := by rw [← hrep]; rfl
  have hkn : w.known.val = (prun actions.val).known := by rw [← hrep]; rfl
  simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte, hw, bind_ok]
  by_cases h1 : dialed.val < w.events.val.length
  · by_cases h2 : answered.val < w.events.val.length
    · have g1 : ¬ dialed ≥ alloc.vec.Vec.len w.events := by scalar_tac
      have g2 : ¬ answered ≥ alloc.vec.Vec.len w.events := by scalar_tac
      simp only [bind_ok, g1, g2, ↓reduceIte, vec_index_ok _ _ h1, vec_index_ok _ _ h2]
      have p1 : dialed.val < (prun actions.val).events.length := by rw [← hev]; exact h1
      have p2 : answered.val < (prun actions.val).events.length := by rw [← hev]; exact h2
      have e1 : w.events.val[dialed.val] = (prun actions.val).events[dialed.val] := by
        simp [hev]
      have e2 : w.events.val[answered.val] = (prun actions.val).events[answered.val] := by
        simp [hev]
      rw [e1, e2]
      generalize ha : (prun actions.val).events[dialed.val] = a
      generalize hb : (prun actions.val).events[answered.val] = b
      cases a <;> cases b <;> try rfl
      rename_i d lis t l' d' t'
      by_cases hl' : l' = lis
      · by_cases hd : d' = d
        · by_cases ht : t' = t
          · subst hl' hd ht
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_ok, ne_eq,
              not_true_eq_false, decide_false, bind_ok, deref_val, clone_ok, witnessed_key_leaked_ok, witnessed_session_leaked_ok,
              computes_ok, ite_ok]
            have hmax : (if dialed < answered then answered else dialed).val =
                max dialed.val answered.val := by
              split_ifs with h <;> simp only [UScalar.lt_equiv] at * <;> omega
            generalize (if dialed < answered then answered else dialed) = both at hmax ⊢
            split_ifs with hA hB
            · rfl
            · rfl
            · simp only [decide_eq_true_eq] at hA hB
              rcases hpd : pderive w.known.val r with _ | u
              · simp
              · by_cases hu : u = t'
                · subst hu
                  rw [hkn] at hpd
                  rcases erasure_prun actions.val (by omega) dialed.val answered.val p1 p2
                    d' l' u ha hb r hpd with ⟨i, hi, hc⟩ | ⟨c, hc, hc', o, k, hce, hx⟩
                  · exact absurd ⟨i, Nat.zero_le _, hi, by rw [hev]; omega,
                      by simp [hev, hc, satisfiesB]⟩ hA
                  · refine absurd ⟨c, Nat.zero_le _, ?_, by rw [hev]; exact hc',
                      by simp [hev, hce, satisfiesB, hx]⟩ hB
                    rw [hmax]; exact hc
                · simp [hu]
          · simp [ht]
        · simp [hd]
      · simp [hl']
    · have g1 : ¬ dialed ≥ alloc.vec.Vec.len w.events := by scalar_tac
      have g2 : answered ≥ alloc.vec.Vec.len w.events := by scalar_tac
      simp only [g1, g2, ↓reduceIte]
  · have g1 : dialed ≥ alloc.vec.Vec.len w.events := by scalar_tac
    simp only [g1, ↓reduceIte]

end
end commonware_verification_sake.formal
