module
public import CommonwareSake.SecretTranscript

/-! # Key confirmation for the listener

The claim `listener_key_confirmation` of `cryptography/src/handshake/sake/formal/claims.rs`
returns true on every input. A dialer's confirmation that the attacker knows was sent by a dialer
that finished with its transcript, or the attacker computes the transcript; so every finish of a
listener has an earlier finish of its dialer with its transcript, or the dialer's key or a session
that the transcript extends leaked. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract formal.claims formal.claims.terms
@[expose] public section

/-! ## The attacker keeps what it knows -/

/-- What the attacker knows in `q` extends what it knows in `p`. -/
def Grows (p q : PTrace) : Prop := p.known <+: q.known

theorem getElem?_prefix {α : Type} {l₁ l₂ : List α} (h : l₁ <+: l₂) {n : Nat} {x : α}
    (hx : l₁[n]? = some x) : l₂[n]? = some x := by
  obtain ⟨c, rfl⟩ := h
  have hn : n < l₁.length := by
    by_contra hc; simp [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hx
  rw [List.getElem?_append_left hn, hx]

/-- A recipe computes what it computed before from more known terms. -/
theorem pderive_grows {k k' : List Term} (h : k <+: k') (r : Recipe) (t : Term)
    (hr : pderive k r = some t) : pderive k' r = some t := by
  induction r generalizing t with
  | Known n => exact getElem?_prefix h hr
  | Signed r ih =>
    simp only [pderive] at hr ⊢
    split at hr
    · rename_i k m hk; rw [ih _ hk]; exact hr
    · simp at hr
  | IdentityOf r ih =>
    simp only [pderive, Option.map_eq_some_iff] at hr ⊢
    obtain ⟨k, hk, rfl⟩ := hr
    exact ⟨k, ih _ hk, rfl⟩
  | Sign a b iha ihb | Commit a b iha ihb | Code a b iha ihb =>
    simp only [pderive] at hr ⊢
    split at hr
    · rename_i a' b' ha hb; rw [iha _ ha, ihb _ hb]; exact hr
    · simp at hr
  | Ephemeral r ih =>
    simp only [pderive] at hr ⊢
    split at hr
    · rename_i n hn; rw [ih _ hn]; exact hr
    · simp at hr
  | Shared a b iha ihb =>
    simp only [pderive] at hr ⊢
    split at hr
    · rename_i n q' ha hb; rw [iha _ ha, ihb _ hb]; exact hr
    · simp at hr
  | Encode r raw ih =>
    simp only [pderive] at hr ⊢
    split at hr
    · rename_i n _ hn; rw [ih _ hn]; exact hr
    · rename_i _ hn; rw [ih _ hn]; exact hr
    · simp at hr
  | _ => exact hr

theorem pstep_grows (p : PTrace) (a : Action) : Grows p (pstep p a) := by
  cases a <;> simp only [pstep, pdial, plisten, pfinishDial, pfinishListen, pcompromise, psend] <;>
    (repeat' split) <;> simp [Grows, List.prefix_append]

/-! ## Dialers' confirmations -/

/-- A dialer's confirmation of `t` that the attacker reaches was sent by a dialer that finished
with `t`, or the attacker computes `t`. -/
def CodeOk (p : PTrace) (s : Term) : Prop :=
  ∀ t, s = .Code t dialerTag → (∃ d l, Event.DialFinished d l t ∈ p.events) ∨
    ∃ r, pderive p.known r = some t

theorem CodeOk.mono {p q : PTrace} (hg : Grows p q) (hev : ∀ e ∈ p.events, e ∈ q.events)
    {s : Term} (h : CodeOk p s) : CodeOk q s := by
  intro t ht
  rcases h t ht with ⟨d, l, h⟩ | ⟨r, h⟩
  · exact .inl ⟨d, l, hev _ h⟩
  · exact .inr ⟨r, pderive_grows hg r t h⟩

/-- Every dialer's confirmation that the attacker knows is accounted for. -/
def CInv (p : PTrace) : Prop := ∀ t ∈ p.known, ∀ s ∈ parts t, CodeOk p s

theorem codeOk_plain {p : PTrace} {s : Term} (h : ∀ t, s ≠ .Code t dialerTag) : CodeOk p s :=
  fun t e => absurd e (h t)

theorem derive_code (p : PTrace) (cinv : CInv p) (r : Recipe) (t : Term)
    (hr : pderive p.known r = some t) : ∀ s ∈ parts t, CodeOk p s := by
  induction r generalizing t with
  | Known n => exact cinv t (List.mem_of_getElem? hr)
  | Signed r ih =>
    simp only [pderive] at hr
    split at hr
    · rename_i k m hk
      simp only [Option.some.injEq] at hr; subst hr
      intro s hs
      exact ih _ hk s (by simp [parts, hs])
    · simp at hr
  | Sign k m ihk ihm =>
    simp only [pderive] at hr
    split at hr
    · rename_i k' m' hk hm
      simp only [Option.some.injEq] at hr; subst hr
      intro s hs
      simp only [parts, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact codeOk_plain (by simp)
      · exact ihm _ hm s hs
    · simp at hr
  | Code a b iha ihb =>
    simp only [pderive] at hr
    split at hr
    · rename_i a' b' ha hb
      simp only [Option.some.injEq] at hr; subst hr
      intro s hs; simp [parts] at hs; subst hs
      intro t ht
      simp only [Term.Code.injEq] at ht; obtain ⟨rfl, -⟩ := ht
      exact .inr ⟨a, ha⟩
    · simp at hr
  | Shared a b iha ihb =>
    simp only [pderive] at hr
    split at hr
    · rename_i n q ha _
      split at hr
      · simp at hr
      simp only [Option.some.injEq] at hr; subst hr
      intro s hs
      have hp : parts (dh n q) = [dh n q] := by
        unfold dh; split <;> (try split) <;> simp [parts]
      rw [hp] at hs; simp at hs; subst hs
      exact codeOk_plain (by unfold dh; split <;> (try split) <;> simp)
    · simp at hr
  | IdentityOf r ih =>
    simp only [pderive, Option.map_eq_some_iff] at hr
    obtain ⟨k, -, rfl⟩ := hr
    intro s hs; simp [parts] at hs; subst hs; exact codeOk_plain (by simp)
  | _ =>
    simp only [pderive] at hr
    repeat' split at hr
    all_goals first
      | (simp only [Option.some.injEq] at hr; subst hr; intro s hs; simp [parts] at hs; subst hs;
          exact codeOk_plain (by simp))
      | simp at hr

theorem cinv_of {p q : PTrace} (cinv : CInv p) (hg : Grows p q)
    (hev : ∀ e ∈ p.events, e ∈ q.events)
    (hbase : ∀ t ∈ q.known, t ∈ p.known ∨ ∀ s ∈ parts t, CodeOk q s) : CInv q := by
  intro t ht s hs
  rcases hbase t ht with h | h
  · exact (cinv t h s hs).mono hg hev
  · exact h s hs

theorem tags_ne' : listenerTag ≠ dialerTag := by simp [listenerTag, dialerTag]

/-- An action that adds no known term keeps the invariant. -/
theorem cinv_same {p q : PTrace} (cinv : CInv p) (hk : q.known = p.known)
    (hev : ∀ e ∈ p.events, e ∈ q.events) : CInv q :=
  cinv_of cinv (by rw [Grows, hk]) hev fun t ht => .inl (hk ▸ ht)

/-- An action that adds known terms that are accounted for keeps the invariant. -/
theorem cinv_add {p q : PTrace} (cinv : CInv p) (new : List Term) (hk : q.known = p.known ++ new)
    (hev : ∀ e ∈ p.events, e ∈ q.events) (hnew : ∀ t ∈ new, ∀ s ∈ parts t, CodeOk q s) :
    CInv q := by
  refine cinv_of cinv (by rw [Grows, hk]; exact List.prefix_append _ _) hev fun t ht => ?_
  rw [hk] at ht
  rcases List.mem_append.mp ht with h | h
  · exact .inl h
  · exact .inr (hnew t h)

/-- An action that leaks a value with no dialer's confirmation in it keeps the invariant. -/
theorem cinv_leak {p q : PTrace} (cinv : CInv p) (x : Term) (hk : q.known = p.known ++ [x])
    (hev : ∀ e ∈ p.events, e ∈ q.events) (hx : ∀ s ∈ parts x, ∀ u, s ≠ .Code u dialerTag) :
    CInv q :=
  cinv_add cinv [x] hk hev fun t ht s hs => by
    simp only [List.mem_singleton] at ht; subst ht; exact codeOk_plain (hx s hs)

/-- An action that sends a message whose fields are accounted for keeps the invariant. -/
theorem cinv_send {p q : PTrace} (cinv : CInv p) (m : Message) (hk : q.known = p.known ++ fields m)
    (hev : ∀ e ∈ p.events, e ∈ q.events) (hm : ∀ t ∈ fields m, ∀ s ∈ parts t, CodeOk q s) :
    CInv q :=
  cinv_add cinv (fields m) hk hev hm

theorem cinv_derived {p q : PTrace} (cinv : CInv p) (hg : Grows p q)
    (hev : ∀ e ∈ p.events, e ∈ q.events) (r : Recipe) (t : Term) (hr : pderive p.known r = some t) :
    ∀ s ∈ parts t, CodeOk q s := fun s hs => (derive_code p cinv r t hr s hs).mono hg hev

theorem cinv_step (p : PTrace) (inv : Inv p) (sent : Sent p) (cinv : CInv p) (a : Action) :
    CInv (pstep p a) := by
  have hg := pstep_grows p a
  obtain ⟨new, hnew, -⟩ := step_events p inv sent a
  have hev : ∀ e ∈ p.events, e ∈ (pstep p a).events := by intro e he; simp [hnew, he]
  cases a with
  | Fresh => exact cinv_leak cinv (.Fresh p.fresh) rfl hev (by simp [parts])
  | CompromiseKey q => exact cinv_leak cinv (.Key q) rfl hev (by simp [parts])
  | CompromiseSession s =>
    simp only [pstep, pcompromise] at hev ⊢
    split_ifs
    · exact cinv
    split
    · exact cinv_leak cinv _ rfl (fun e he => by simp [he]) (by simp [parts])
    · rename_i l d t hs
      obtain ⟨e, ns, now, y, msg, rfl⟩ := inv.sessions _ (List.mem_of_getElem? hs)
      exact cinv_leak cinv _ rfl (fun e he => by simp [he]) (by simp [parts, listenSecret])
    · exact cinv
  | SendSyn t e g =>
    simp only [pstep] at hg hev ⊢
    split
    · rename_i e' g' he' hg'
      simp only [he', hg'] at hg hev
      refine cinv_send cinv _ rfl hev fun x hx => ?_
      simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact cinv_derived cinv hg hev _ _ he'
      · exact cinv_derived cinv hg hev _ _ hg'
    · exact cinv
  | SendSynAck t e g c =>
    simp only [pstep] at hg hev ⊢
    split
    · rename_i e' g' c' he' hg' hc'
      simp only [he', hg', hc'] at hg hev
      refine cinv_send cinv _ rfl hev fun x hx => ?_
      simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact cinv_derived cinv hg hev _ _ he'
      · exact cinv_derived cinv hg hev _ _ hg'
      · exact cinv_derived cinv hg hev _ _ hc'
    · exact cinv
  | SendAck c =>
    simp only [pstep] at hg hev ⊢
    split
    · rename_i c' hc'
      simp only [hc'] at hg hev
      refine cinv_send cinv _ rfl hev fun x hx => ?_
      simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact cinv_derived cinv hg hev _ _ hc'
    · exact cinv
  | Dial a =>
    obtain ⟨d, l, ns, e, now, st, en⟩ := a
    refine cinv_send cinv _ rfl hev fun x hx => ?_
    simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact fun s hs => codeOk_plain (by simp [parts] at hs; subst hs; simp)
    · exact fun s hs => codeOk_plain (by
        simp only [parts, dialSigned, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> simp)
  | Listen a =>
    obtain ⟨l, d, ns, e, now, st, en, syn⟩ := a
    simp only [pstep, plisten] at hev ⊢
    split
    · rename_i msg hm
      split
      · rename_i agreed a' hr
        obtain ⟨rfl, rfl, -⟩ := listenStart_ok hr
        refine cinv_send cinv _ rfl (fun e he => by simp [psend, he]) fun x hx => ?_
        simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact fun s hs => codeOk_plain (by simp [parts] at hs; subst hs; simp)
        · exact fun s hs => codeOk_plain (by
            simp only [parts, listenSigned, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl <;> simp)
        · intro s hs u hu
          simp [parts] at hs; subst hs
          simp only [Term.Code.injEq] at hu
          exact absurd hu.2 tags_ne'
      · exact cinv_same cinv rfl fun e he => he
    · exact cinv
  | FinishDial s h =>
    simp only [pstep, pfinishDial] at hev ⊢
    split_ifs
    · exact cinv
    split
    · rename_i msg d l x t st en hm hs
      split
      · rename_i ack agreed hr
        obtain ⟨rfl, rfl, -, -⟩ := dialEnd_ok hr
        refine cinv_send cinv _ rfl (fun e he => by simp [psend, he]) fun x hx => ?_
        simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        intro s hs u hu
        simp [parts] at hs; subst hs
        simp only [Term.Code.injEq] at hu
        obtain ⟨rfl, -⟩ := hu
        exact .inl ⟨d, l, by simp [psend]⟩
      · exact cinv_same cinv rfl fun e he => he
    · exact cinv
  | FinishListen s h =>
    simp only [pstep, pfinishListen] at hev ⊢
    split_ifs
    · exact cinv
    split
    · split
      · exact cinv_same cinv rfl fun e he => by simp [he]
      · exact cinv_same cinv rfl fun e he => he
    · exact cinv

theorem cinv_prun (l : List Action) : CInv (prun l) := by
  induction l using List.reverseRecOn with
  | nil => intro t ht; simp [prun, empty] at ht
  | append_singleton l a ih =>
    rw [prun_snoc]
    exact cinv_step _ (inv_prun l) (sent_prun l) ih a

/-! ## Key confirmation -/

/-- A dialer's secret transcript that is a listener's names the same two participants. -/
theorem names_match {e e' : Bool} {ns ns' now now' d d' l l' : Std.U64} {x y : Std.Usize}
    {msg : rules.SynAck Term Term Term} {msgL : rules.Syn Term Term}
    (h : dialSecret x (dialKept e' (start ns' e') now' d' (ident l') x) msg =
      listenSecret e (start ns e) now l (ident d) y msgL) : d' = d ∧ l' = l := by
  cases e <;> cases e' <;>
    simp [dialSecret, dialSignedBack, dialKept, dialSigned, listenSecret, listenSigned,
      listenOpening, start, ident] at h
  all_goals tauto

theorem listenEnd_code {t c agreed : Term} (h : listenEnd t c = .some agreed) :
    c = .Code t dialerTag ∧ agreed = t := by
  unfold listenEnd at h; split_ifs at h with hc
  simp only [Option.some.injEq] at h
  exact ⟨hc, h.symm⟩

/-- What a listener's finish rests on: its dialer finished with its transcript, or the dialer's
key leaked, or a session that the transcript extends leaked. -/
def Confirmed (es : List Event) (lis d : Std.U64) (t : Term) : Prop :=
  Event.DialFinished d lis t ∈ es ∨ Event.KeyCompromised d ∈ es ∨ SessionLeaked es t

theorem kc_step (l : List Action) (hl : l.length ≤ Usize.max) (a : Action) :
    ∃ new, (pstep (prun l) a).events = (prun l).events ++ new ∧
      ∀ lis d t, .ListenFinished lis d t ∈ new → Confirmed (prun l).events lis d t := by
  cases a with
  | FinishListen s h =>
    simp only [pstep, pfinishListen]
    split_ifs
    · exact ⟨[], by simp, by simp⟩
    split
    · rename_i c lis d t hm hs
      split
      · rename_i agreed hr
        obtain ⟨rfl, ha⟩ := listenEnd_code hr
        rw [ha]
        refine ⟨_, rfl, fun lis' d' t' h' => ?_⟩
        simp only [List.mem_singleton, Event.ListenFinished.injEq] at h'
        obtain ⟨h1, h2, h3⟩ := h'
        rw [h1, h2, h3]
        have hses := List.mem_of_getElem? hs
        have hc : Term.Code t dialerTag ∈ (prun l).known :=
          sent_prun l _ (List.mem_of_getElem? hm) _ (by simp [fields])
        rcases cinv_prun l _ hc _ (mem_parts_self _) t rfl with ⟨d', l', hf⟩ | ⟨r, hr⟩
        · obtain ⟨x, kept, st, en, msg, hds, heq⟩ := (links_prun l).dial _ _ _ hf
          obtain ⟨e', ns', now', hkept⟩ := (inv_prun l).sessions _ hds
          obtain ⟨e, ns, now, y, msgL, rfl⟩ := (inv_prun l).sessions _ hses
          rw [hkept] at heq
          obtain ⟨rfl, rfl⟩ := names_match heq.symm
          exact .inl hf
        · rcases listeners_prun l lis d t hses with hk | ⟨kept, hst, hext⟩
          · exact .inr (.inl hk)
          · exact .inr (.inr (session_secret_prun l hl lis d t hses kept hst hext r hr))
      · exact ⟨[], by simp, by simp⟩
    · exact ⟨[], by simp, by simp⟩
  | _ =>
    simp only [pstep, pcompromise, pdial, plisten, pfinishDial, psend]
    repeat' split
    all_goals first
      | (refine ⟨[], ?_, ?_⟩ <;> simp; done)
      | (refine ⟨[_], rfl, ?_⟩; simp)

/-- Every finish of a listener has an earlier finish of its dialer with its transcript, compromise
of its dialer's key, or compromise of a session that its transcript extends. -/
def KeyConfirmed (es : List Event) : Prop :=
  ∀ j (hj : j < es.length) lis d t, es[j] = .ListenFinished lis d t →
    ∃ i, ∃ hi : i < j, satisfiesB (es[i]'(by omega)) (.Finished d lis t) = true ∨
      satisfiesB (es[i]'(by omega)) (.SessionLeaked t) = true

theorem key_confirmed_prun (l : List Action) (hl : l.length ≤ Usize.max) :
    KeyConfirmed (prun l).events := by
  induction l using List.reverseRecOn with
  | nil => intro j hj; simp [prun, empty] at hj
  | append_singleton l a ih =>
    simp only [List.length_append, List.length_singleton] at hl
    rw [prun_snoc]
    obtain ⟨new, heq, hnew⟩ := kc_step l (by omega) a
    rw [heq]
    intro j hj lis d t hjt
    by_cases hlt : j < (prun l).events.length
    · rw [List.getElem_append_left hlt] at hjt
      obtain ⟨i, hi, hc⟩ := ih (by omega) j hlt lis d t hjt
      exact ⟨i, hi, by rwa [List.getElem_append_left (by omega)]⟩
    · rw [List.getElem_append_right (by omega)] at hjt
      have hjl : j < (prun l).events.length + new.length := by simpa using hj
      have found : ∀ ev ∈ (prun l).events, satisfiesB ev (.Finished d lis t) = true ∨
          satisfiesB ev (.SessionLeaked t) = true →
          ∃ i, ∃ hi : i < j, satisfiesB (((prun l).events ++ new)[i]'(by
            simp only [List.length_append]; omega)) (.Finished d lis t) = true ∨
            satisfiesB (((prun l).events ++ new)[i]'(by simp only [List.length_append]; omega))
              (.SessionLeaked t) = true := by
        intro ev hev hs
        obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hev
        exact ⟨i, by omega, by rw [List.getElem_append_left hi, hie]; exact hs⟩
      rcases hnew lis d t (hjt ▸ List.getElem_mem _) with hf | hk | ⟨o, kept, hm, hx⟩
      · exact found _ hf (.inl (by simp [satisfiesB]))
      · exact found _ hk (.inl (by simp [satisfiesB]))
      · exact found _ hm (.inr (by simp [satisfiesB, hx]))

open Classical in
theorem listener_key_confirmation_true (input : formal.claims.inputs.AtTime) :
    formal.claims.listener_key_confirmation input = RustM.ok true := by
  obtain ⟨schedule, time⟩ := input
  simp only [formal.claims.listener_key_confirmation]
  generalize alloc.vec.Vec.deref schedule = actions
  simp only [formal.claims.listener_key_confirmation, too_long_ok, bind_ok]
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
      simp only [bind_ok, clone_ok, witnessed_finished_ok, witnessed_session_leaked_ok, deref_val]
      obtain ⟨i, hi, hc⟩ := key_confirmed_prun actions.val (by omega) time.val
        (hev ▸ ht) lis d t (by simpa [hev] using he)
      have hil : i < w.events.val.length := by omega
      have hi' : w.events.val[i] = (prun actions.val).events[i]'(hev ▸ hil) := by simp [hev]
      rcases hc with hc | hc
      · have : decide (∃ j, (0#usize).val ≤ j ∧ j < time.val ∧ ∃ h : j < w.events.val.length,
            satisfiesB w.events.val[j] (.Finished d lis t) = true) = true := by
          simp only [decide_eq_true_eq]
          exact ⟨i, Nat.zero_le _, hi, hil, by rw [hi']; exact hc⟩
        simp only [this, ↓reduceIte]
      · split_ifs
        · rfl
        · congr 1
          simp only [decide_eq_true_eq]
          exact ⟨i, Nat.zero_le _, hi, hil, by rw [hi']; exact hc⟩
    | _ => rfl
  · have hge : time ≥ alloc.vec.Vec.len w.events := by scalar_tac
    simp [hge]

end
end commonware_verification_sake.formal
