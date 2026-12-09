module
public import CommonwareSake.Confirmation

/-! # Injective agreement

The claim `injective_agreement` of `cryptography/src/handshake/sake/formal/claims.rs` returns
true on every input: no two finishes of dialers share a transcript, and no two finishes of
listeners do. A finish names the session that took it, a secret transcript fixes its session's
fresh value and so the session, and a session is taken once. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract formal.claims formal.claims.terms
@[expose] public section

/-- Every finish was logged by a session that its last step took. -/
structure Taken (p : PTrace) : Prop where
  /-- A dialer's finish. -/
  dial : ∀ d l t, Event.DialFinished d l t ∈ p.events → ∃ s ∈ p.finished,
    ∃ x kept st en msg, p.sessions[s.val]? = some (.Dialer d l x kept st en) ∧
      t = dialSecret x kept msg
  /-- A listener's finish. -/
  listen : ∀ l d t, Event.ListenFinished l d t ∈ p.events → ∃ s ∈ p.finished,
    p.sessions[s.val]? = some (.Listener l d t)

theorem sessions_prefix (p : PTrace) (a : Action) : p.sessions <+: (pstep p a).sessions := by
  cases a <;> simp only [pstep, pdial, plisten, pfinishDial, pfinishListen, pcompromise, psend] <;>
    (repeat' split) <;> simp

theorem finished_mono (p : PTrace) (a : Action) :
    ∀ s ∈ p.finished, s ∈ (pstep p a).finished := by
  cases a <;> simp only [pstep, pdial, plisten, pfinishDial, pfinishListen, pcompromise, psend] <;>
    (repeat' split) <;> simp_all

theorem taken_step (p : PTrace) (hk : Taken p) (a : Action) :
    Taken (pstep p a) := by
  have hs := sessions_prefix p a
  have hf := finished_mono p a
  have keep : ∀ q : PTrace, p.sessions <+: q.sessions → (∀ s ∈ p.finished, s ∈ q.finished) →
      (∀ d l t, Event.DialFinished d l t ∈ q.events → Event.DialFinished d l t ∈ p.events) →
      (∀ l d t, Event.ListenFinished l d t ∈ q.events → Event.ListenFinished l d t ∈ p.events) →
      Taken q := by
    intro q hs hf h1 h2
    refine ⟨fun d l t h => ?_, fun l d t h => ?_⟩
    · obtain ⟨s, hm, x, kept, st, en, msg, hss, rfl⟩ := hk.dial d l t (h1 _ _ _ h)
      exact ⟨s, hf _ hm, x, kept, st, en, msg, getElem?_prefix hs hss, rfl⟩
    · obtain ⟨s, hm, hss⟩ := hk.listen l d t (h2 _ _ _ h)
      exact ⟨s, hf _ hm, getElem?_prefix hs hss⟩
  cases a with
  | FinishDial s h =>
    simp only [pstep, pfinishDial, psend]
    split_ifs
    · exact hk
    split
    · rename_i msg d l x t st en hm hss
      split
      · rename_i ack agreed hr
        obtain ⟨rfl, -⟩ := dialEnd_ok hr
        refine ⟨fun d' l' t' h' => ?_, fun l' d' t' h' => ?_⟩
        · simp only [List.mem_append, List.mem_singleton, Event.DialFinished.injEq] at h'
          rcases h' with h' | ⟨rfl, rfl, rfl⟩
          · obtain ⟨s', hm', x', kept', st', en', msg', hss', rfl⟩ := hk.dial _ _ _ h'
            exact ⟨s', by simp [hm'], x', kept', st', en', msg', hss', rfl⟩
          · exact ⟨s, by simp, x, t, st, en, msg, hss, rfl⟩
        · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h'
          obtain ⟨s', hm', hss'⟩ := hk.listen _ _ _ h'
          exact ⟨s', by simp [hm'], hss'⟩
      · exact keep _ (List.prefix_refl _) (fun s hs => by simp [hs]) (fun _ _ _ h => h)
          (fun _ _ _ h => h)
    · exact hk
  | FinishListen s h =>
    simp only [pstep, pfinishListen]
    split_ifs
    · exact hk
    split
    · rename_i c l d t hm hss
      split
      · rename_i agreed hr
        rw [listenEnd_some hr]
        refine ⟨fun d' l' t' h' => ?_, fun l' d' t' h' => ?_⟩
        · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h'
          obtain ⟨s', hm', x', kept', st', en', msg', hss', rfl⟩ := hk.dial _ _ _ h'
          exact ⟨s', by simp [hm'], x', kept', st', en', msg', hss', rfl⟩
        · simp only [List.mem_append, List.mem_singleton, Event.ListenFinished.injEq] at h'
          rcases h' with h' | ⟨rfl, rfl, rfl⟩
          · obtain ⟨s', hm', hss'⟩ := hk.listen _ _ _ h'
            exact ⟨s', by simp [hm'], hss'⟩
          · exact ⟨s, by simp, hss⟩
      · exact keep _ (List.prefix_refl _) (fun s hs => by simp [hs]) (fun _ _ _ h => h)
          (fun _ _ _ h => h)
    · exact hk
  | _ =>
    refine keep _ hs hf (fun d l t h => ?_) (fun l d t h => ?_) <;>
      simp only [pstep, pdial, plisten, pcompromise, psend] at h <;>
      (repeat' split at h) <;> simpa using h

theorem taken_prun (l : List Action) : Taken (prun l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨by simp [prun, empty], by simp [prun, empty]⟩
  | append_singleton l a ih =>
    rw [prun_snoc]
    exact taken_step _ ih a

theorem dialSecret_kept {x x' : Std.Usize} {kept kept' : Term}
    {msg msg' : rules.SynAck Term Term Term}
    (h : dialSecret x kept msg = dialSecret x' kept' msg') : kept = kept' := by
  simp only [dialSecret, dialSignedBack, Term.Commit.injEq] at h
  exact h.1.1.1

theorem dialKept_fresh {e e' : Bool} {t t' : Term} {now now' d d' : Std.U64} {l l' : Term}
    {x x' : Std.Usize} (h : dialKept e t now d l x = dialKept e' t' now' d' l' x') : x = x' := by
  cases e <;> cases e' <;> simp [dialKept, dialSigned] at h <;> tauto

/-- A session that is not taken yet logs no finish with a transcript that an earlier finish has. -/
theorem fresh_finish (l : List Action) (hl : l.length ≤ Usize.max) (a : Action) :
    ∃ new, (pstep (prun l) a).events = (prun l).events ++ new ∧ new.length ≤ 1 ∧
      (∀ d l' t, .DialFinished d l' t ∈ new →
        ∀ d' l'', .DialFinished d' l'' t ∉ (prun l).events) ∧
      (∀ l' d t, .ListenFinished l' d t ∈ new →
        ∀ l'' d', .ListenFinished l'' d' t ∉ (prun l).events) := by
  have inv := inv_prun l
  have sinv := sinv_prun l hl
  have hk := taken_prun l
  have same : ∀ s s' : Std.Usize, (hs : s.val < (prun l).sessions.length) →
      (hs' : s'.val < (prun l).sessions.length) → ∀ n,
      SecretOf (prun l).sessions[s.val] n → SecretOf (prun l).sessions[s'.val] n → s = s' :=
    fun s s' hs hs' n h h' => UScalar.eq_of_val_eq (sinv.unique _ _ hs hs' n h h')
  have bound : ∀ (s : Std.Usize) q, (prun l).sessions[s.val]? = some q →
      ∃ hs : s.val < (prun l).sessions.length, (prun l).sessions[s.val] = q := by
    intro s q h
    have hs : s.val < (prun l).sessions.length := by
      by_contra hc; simp [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at h
    exact ⟨hs, by simpa [List.getElem?_eq_getElem hs] using h⟩
  cases a with
  | FinishDial s h =>
    simp only [pstep, pfinishDial, psend]
    split_ifs with hnot
    · exact ⟨[], by simp, by simp, by simp, by simp⟩
    split
    · rename_i msg d l' x t st en hm hss
      split
      · rename_i ack agreed hr
        obtain ⟨rfl, -⟩ := dialEnd_ok hr
        refine ⟨_, rfl, by simp, fun d1 l1 t1 h1 d' l'' h2 => ?_, by simp⟩
        simp only [List.mem_singleton, Event.DialFinished.injEq] at h1
        obtain ⟨-, -, rfl⟩ := h1
        obtain ⟨s', hm', x', kept', st', en', msg', hss', heq⟩ := hk.dial _ _ _ h2
        have hkept := dialSecret_kept heq
        obtain ⟨hs, hes⟩ := bound s _ hss
        obtain ⟨hs', hes'⟩ := bound s' _ hss'
        obtain ⟨e, ns, now, hk1⟩ := inv.sessions (.Dialer d l' x t st en)
          (by rw [← hes]; exact List.getElem_mem hs)
        obtain ⟨e', ns', now', hk2⟩ := inv.sessions (.Dialer d' l'' x' kept' st' en')
          (by rw [← hes']; exact List.getElem_mem hs')
        rw [hk1, hk2] at hkept
        have hx := dialKept_fresh hkept
        have : s = s' := same s s' hs hs' x (by rw [hes]; rfl) (by rw [hes', ← hx]; rfl)
        exact hnot (this ▸ hm')
      · exact ⟨[], by simp, by simp, by simp, by simp⟩
    · exact ⟨[], by simp, by simp, by simp, by simp⟩
  | FinishListen s h =>
    simp only [pstep, pfinishListen]
    split_ifs with hnot
    · exact ⟨[], by simp, by simp, by simp, by simp⟩
    split
    · rename_i c l' d t hm hss
      split
      · rename_i agreed hr
        rw [listenEnd_some hr]
        refine ⟨_, rfl, by simp, by simp, fun l1 d1 t1 h1 l'' d' h2 => ?_⟩
        simp only [List.mem_singleton, Event.ListenFinished.injEq] at h1
        obtain ⟨-, -, rfl⟩ := h1
        obtain ⟨s', hm', hss'⟩ := hk.listen _ _ _ h2
        obtain ⟨hs, hes⟩ := bound s _ hss
        obtain ⟨hs', hes'⟩ := bound s' _ hss'
        obtain ⟨e, ns, now, y, msg, ht⟩ := inv.sessions (.Listener l' d t1)
          (by rw [← hes]; exact List.getElem_mem hs)
        obtain ⟨e', ns', now', y', msg', ht'⟩ := inv.sessions (.Listener l'' d' t1)
          (by rw [← hes']; exact List.getElem_mem hs')
        have hy : y = y' := listenSecret_fresh (ht.symm.trans ht')
        have : s = s' := same s s' hs hs' y (by rw [hes]; exact ⟨e, ns, now, msg, ht⟩)
          (by rw [hes', hy]; exact ⟨e', ns', now', msg', ht'⟩)
        exact hnot (this ▸ hm')
      · exact ⟨[], by simp, by simp, by simp, by simp⟩
    · exact ⟨[], by simp, by simp, by simp, by simp⟩
  | _ =>
    simp only [pstep, pcompromise, pdial, plisten, psend]
    repeat' split
    all_goals first
      | (refine ⟨[], ?_, ?_, ?_, ?_⟩ <;> simp; done)
      | (refine ⟨[_], rfl, by simp, ?_, ?_⟩ <;> simp)

/-- No two finishes of dialers share a transcript, and no two finishes of listeners do. -/
def Distinct (es : List Event) : Prop :=
  ∀ i j (hi : i < es.length) (hj : j < es.length), i ≠ j →
    (∀ d l d' l' t, es[i] = .DialFinished d l t → es[j] ≠ .DialFinished d' l' t) ∧
    (∀ l d l' d' t, es[i] = .ListenFinished l d t → es[j] ≠ .ListenFinished l' d' t)

theorem distinct_prun (l : List Action) (hl : l.length ≤ Usize.max) : Distinct (prun l).events := by
  induction l using List.reverseRecOn with
  | nil => intro i j hi; simp [prun, empty] at hi
  | append_singleton l a ih =>
    simp only [List.length_append, List.length_singleton] at hl
    rw [prun_snoc]
    obtain ⟨new, heq, hlen, hd, hlis⟩ := fresh_finish l (by omega) a
    have ih := ih (by omega)
    rw [heq]
    intro i j hi hj hij
    simp only [List.length_append] at hi hj
    have n := (prun l).events.length
    have old : ∀ k (hk : k < (prun l).events.length),
        ((prun l).events ++ new)[k]'(by simp only [List.length_append]; omega) =
          (prun l).events[k] := fun k hk => List.getElem_append_left hk
    have fresh : ∀ k (hk : (prun l).events.length ≤ k)
        (hk' : k < (prun l).events.length + new.length),
        ((prun l).events ++ new)[k]'(by simp only [List.length_append]; omega) ∈ new := by
      intro k hk hk'
      rw [List.getElem_append_right hk]; exact List.getElem_mem _
    by_cases hi' : i < (prun l).events.length <;> by_cases hj' : j < (prun l).events.length
    · rw [old i hi', old j hj']; exact ih i j hi' hj' hij
    · refine ⟨fun d l1 d' l' t h1 h2 => ?_, fun l1 d l' d' t h1 h2 => ?_⟩
      · have := fresh j (by omega) hj; rw [h2] at this
        exact hd _ _ _ this d l1 (by rw [old i hi'] at h1; rw [← h1]; exact List.getElem_mem _)
      · have := fresh j (by omega) hj; rw [h2] at this
        exact hlis _ _ _ this l1 d (by rw [old i hi'] at h1; rw [← h1]; exact List.getElem_mem _)
    · refine ⟨fun d l1 d' l' t h1 h2 => ?_, fun l1 d l' d' t h1 h2 => ?_⟩
      · have := fresh i (by omega) hi; rw [h1] at this
        exact hd _ _ _ this d' l' (by rw [old j hj'] at h2; rw [← h2]; exact List.getElem_mem _)
      · have := fresh i (by omega) hi; rw [h1] at this
        exact hlis _ _ _ this l' d' (by rw [old j hj'] at h2; rw [← h2]; exact List.getElem_mem _)
    · omega

theorem injective_agreement_true (input : formal.claims.inputs.InjectiveAgreement) :
    formal.claims.injective_agreement input = RustM.ok true := by
  obtain ⟨schedule, first, second⟩ := input
  simp only [formal.claims.injective_agreement]
  generalize alloc.vec.Vec.deref schedule = actions
  simp only [formal.claims.injective_agreement, too_long_ok, bind_ok]
  by_cases hl : Usize.max / 3 < actions.val.length
  · simp [hl]
  obtain ⟨w, hw, hrep⟩ := execute_ok actions (by omega)
  have hev : w.events.val = (prun actions.val).events := by rw [← hrep]; rfl
  have hd := distinct_prun actions.val (by omega)
  simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte, hw, bind_ok]
  by_cases h1 : first.val < w.events.val.length
  · by_cases h2 : second.val < w.events.val.length
    · have g1 : ¬ first ≥ alloc.vec.Vec.len w.events := by scalar_tac
      have g2 : ¬ second ≥ alloc.vec.Vec.len w.events := by scalar_tac
      simp only [g1, g2, ↓reduceIte]
      by_cases heq : first = second
      · simp [heq]
      · have hne : first.val ≠ second.val := fun h => heq (UScalar.eq_of_val_eq h)
        simp only [heq, ↓reduceIte, bind_ok, vec_index_ok _ _ h1, vec_index_ok _ _ h2]
        obtain ⟨hdial, hlisten⟩ := hd first.val second.val (by rw [← hev]; exact h1)
          (by rw [← hev]; exact h2) hne
        have e1 : w.events.val[first.val] = (prun actions.val).events[first.val]'(by
          rw [← hev]; exact h1) := by simp [hev]
        have e2 : w.events.val[second.val] = (prun actions.val).events[second.val]'(by
          rw [← hev]; exact h2) := by simp [hev]
        rw [e1, e2]
        have hf1 : first.val < (prun actions.val).events.length := by rw [← hev]; exact h1
        have hf2 : second.val < (prun actions.val).events.length := by rw [← hev]; exact h2
        generalize ha : (prun actions.val).events[first.val] = a at hdial hlisten
        generalize hb : (prun actions.val).events[second.val] = b at hdial hlisten
        cases a <;> cases b <;> simp only [ne_ok]
        all_goals first
          | (congr 1; simp only [decide_eq_true_eq]; rintro rfl
             first
              | exact hdial _ _ _ _ _ rfl rfl
              | exact hlisten _ _ _ _ _ rfl rfl)
    · have g2 : second ≥ alloc.vec.Vec.len w.events := by scalar_tac
      have g1 : ¬ first ≥ alloc.vec.Vec.len w.events := by scalar_tac
      simp only [g1, g2, ↓reduceIte]
  · have g1 : first ≥ alloc.vec.Vec.len w.events := by scalar_tac
    simp only [g1, ↓reduceIte]

end
end commonware_verification_sake.formal
