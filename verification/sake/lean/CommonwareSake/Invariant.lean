module
public import CommonwareSake.Run

/-! What holds on every run, for the security statements. Checked. The attacker reaches a value
only from what it knows and public values, and opens only signatures. So every
identity key that it reaches leaked, and every signature under an identity key that it reaches
was made by that participant's honest step, or the key leaked. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract
@[expose] public section

/-! ## What the attacker reaches -/

/-- A term and, inside a signature, the message it signs: what opening a term gives. -/
def parts : Term → List Term
  | .Signature k m => .Signature k m :: parts m
  | t => [t]

theorem mem_parts_self (t : Term) : t ∈ parts t := by
  cases t <;> simp [parts]

/-- What the attacker knows: every field of every message sent and every leaked value. -/
abbrev base (p : PTrace) : List Term := p.known

/-- A dialer's honest signature: `q` started a handshake and signed `m`. -/
def DialSigned (es : List Event) (q : Std.U64) (m : Term) : Prop :=
  ∃ e ns now l x, .DialStarted q l (dialKept e (start ns e) now q (ident l) x) ∈ es ∧
    m = dialSigned e (start ns e) now q (ident l) x

/-- A listener's honest signature: `q` answered a `Syn` and signed `m`. -/
def ListenSigned (es : List Event) (q : Std.U64) (m : Term) : Prop :=
  ∃ e ns now d y msg,
    .ListenAnswered q d (listenSecret e (start ns e) now q (ident d) y msg) ∈ es ∧
    m = listenSigned e (start ns e) now q (ident d) y msg

/-- A term that the attacker may reach: an identity key only if it leaked, and a signature under
an identity key only if its owner made it or the key leaked. -/
def Safe (es : List Event) (s : Term) : Prop :=
  (∀ q, s = .Key q → .KeyCompromised q ∈ es) ∧
  (∀ q m, s = .Signature (.Key q) m →
    .KeyCompromised q ∈ es ∨ DialSigned es q m ∨ ListenSigned es q m)

theorem Safe.mono {es es' : List Event} (h : ∀ e ∈ es, e ∈ es') {s : Term} (hs : Safe es s) :
    Safe es' s := by
  obtain ⟨hk, hsig⟩ := hs
  refine ⟨fun q hq => h _ (hk q hq), fun q m hq => ?_⟩
  rcases hsig q m hq with c | ⟨e, ns, now, l, x, hm, rfl⟩ | ⟨e, ns, now, d, y, msg, hm, rfl⟩
  · exact .inl (h _ c)
  · exact .inr (.inl ⟨e, ns, now, l, x, h _ hm, rfl⟩)
  · exact .inr (.inr ⟨e, ns, now, d, y, msg, h _ hm, rfl⟩)

/-- What a session keeps is what its first step returned. -/
def SessionOk : Session → Prop
  | .Dialer d l x kept _ _ => ∃ e ns now, kept = dialKept e (start ns e) now d (ident l) x
  | .Listener l d t => ∃ e ns now y msg, t = listenSecret e (start ns e) now l (ident d) y msg

/-- What holds on every run. -/
structure Inv (p : PTrace) : Prop where
  /-- Every part of what the attacker reads is safe. -/
  safe : ∀ t ∈ base p, ∀ s ∈ parts t, Safe p.events s
  /-- Every session keeps what its first step returned. -/
  sessions : ∀ q ∈ p.sessions, SessionOk q

theorem safe_plain {es : List Event} {s : Term} (hk : ∀ q, s ≠ .Key q)
    (hsig : ∀ k m, s ≠ .Signature k m) : Safe es s :=
  ⟨fun q h => absurd h (hk q), fun _ m h => absurd h (hsig _ m)⟩

/-- Everything the attacker derives is safe in every part. -/
theorem derive_safe (p : PTrace) (inv : Inv p) (r : Recipe) (t : Term)
    (h : pderive p.known r = some t) : ∀ s ∈ parts t, Safe p.events s := by
  induction r generalizing t with
  | Name n | Version n | Label n | Time n =>
    simp only [pderive, Option.some.injEq] at h; subst h
    intro s hs; simp [parts] at hs; subst hs
    exact safe_plain (by simp) (by simp)
  | Identity q =>
    simp only [pderive, Option.some.injEq] at h; subst h
    intro s hs; simp [parts] at hs; subst hs
    exact safe_plain (by simp) (by simp)
  | Known n => exact inv.safe t (List.mem_of_getElem? h)
  | Signed r ih =>
    simp only [pderive] at h
    split at h
    · rename_i k m hk
      simp only [Option.some.injEq] at h; subst h
      intro s hs
      exact ih _ hk s (by simp [parts, hs])
    · simp at h
  | IdentityOf r ih =>
    simp only [pderive, Option.map_eq_some_iff] at h
    obtain ⟨k, -, rfl⟩ := h
    intro s hs; simp [parts] at hs; subst hs
    exact safe_plain (by simp) (by simp)
  | Sign k m ihk ihm =>
    simp only [pderive] at h
    split at h
    · rename_i k' m' hk hm
      simp only [Option.some.injEq] at h; subst h
      intro s hs
      simp only [parts, List.mem_cons] at hs
      rcases hs with rfl | hs
      · refine ⟨fun q h => by simp at h, fun q m'' heq => ?_⟩
        simp only [Term.Signature.injEq] at heq
        obtain ⟨rfl, -⟩ := heq
        exact .inl ((ihk _ hk (.Key q) (mem_parts_self _)).1 q rfl)
      · exact ihm _ hm s hs
    · simp at h
  | Ephemeral r ih =>
    simp only [pderive] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro s hs; simp [parts] at hs; subst hs
      exact safe_plain (by simp) (by simp)
    · simp at h
  | LowOrder raw =>
    simp only [pderive, Option.some.injEq] at h; subst h
    intro s hs; simp [parts] at hs; subst hs
    exact safe_plain (by simp) (by simp)
  | Encode r raw ih =>
    simp only [pderive] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro s hs; simp [parts] at hs; subst hs
      exact safe_plain (by simp) (by simp)
    · simp only [Option.some.injEq] at h; subst h
      intro s hs; simp [parts] at hs; subst hs
      exact safe_plain (by simp) (by simp)
    · simp at h
  | Shared a b iha ihb =>
    simp only [pderive] at h
    split at h
    · rename_i n q _ _
      split at h
      · simp at h
      simp only [Option.some.injEq] at h; subst h
      intro s hs
      have : parts (dh n q) = [dh n q] := by
        unfold dh; split <;> (try split) <;> simp [parts]
      rw [this] at hs; simp at hs; subst hs
      exact safe_plain (by unfold dh; split <;> (try split) <;> simp)
        (by unfold dh; split <;> (try split) <;> simp)
    · simp at h
  | Commit a b iha ihb =>
    simp only [pderive] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro s hs; simp [parts] at hs; subst hs
      exact safe_plain (by simp) (by simp)
    · simp at h
  | Code a b iha ihb =>
    simp only [pderive] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro s hs; simp [parts] at hs; subst hs
      exact safe_plain (by simp) (by simp)
    · simp at h

/-! ## Every action keeps the invariant -/

theorem inv_of {p q : PTrace} (inv : Inv p) (hev : ∀ e ∈ p.events, e ∈ q.events)
    (hbase : ∀ t ∈ base q, t ∈ base p ∨ ∀ s ∈ parts t, Safe q.events s)
    (hses : ∀ x ∈ q.sessions, x ∈ p.sessions ∨ SessionOk x) : Inv q := by
  refine ⟨fun t ht s hs => ?_, fun x hx => ?_⟩
  · rcases hbase t ht with h | h
    · exact (inv.safe t h s hs).mono hev
    · exact h s hs
  · rcases hses x hx with h | h
    · exact inv.sessions x h
    · exact h

theorem parts_commit (a b : Term) : parts (.Commit a b) = [.Commit a b] := rfl

theorem safe_commit (es : List Event) (a b : Term) : ∀ s ∈ parts (.Commit a b), Safe es s := by
  intro s hs; simp [parts] at hs; subst hs; exact safe_plain (by simp) (by simp)

theorem safe_code (es : List Event) (a b : Term) : ∀ s ∈ parts (.Code a b), Safe es s := by
  intro s hs; simp [parts] at hs; subst hs; exact safe_plain (by simp) (by simp)

theorem safe_fresh (es : List Event) (n : Std.Usize) : ∀ s ∈ parts (.Fresh n), Safe es s := by
  intro s hs; simp [parts] at hs; subst hs; exact safe_plain (by simp) (by simp)

theorem safe_ephemeral (es : List Event) (n : Std.Usize) :
    ∀ s ∈ parts (.Ephemeral n 0#u64), Safe es s := by
  intro s hs; simp [parts] at hs; subst hs; exact safe_plain (by simp) (by simp)

theorem dialSigned_commit (e : Bool) (t : Term) (now d : Std.U64) (l : Term) (x : Std.Usize) :
    ∃ a b, dialSigned e t now d l x = .Commit a b := ⟨_, _, rfl⟩

theorem listenSigned_commit (e : Bool) (t : Term) (now l : Std.U64) (d : Term) (y : Std.Usize)
    (msg : rules.Syn Term Term) : ∃ a b, listenSigned e t now l d y msg = .Commit a b :=
  ⟨_, _, rfl⟩

theorem listenSecret_commit (e : Bool) (t : Term) (now l : Std.U64) (d : Term) (y : Std.Usize)
    (msg : rules.Syn Term Term) : ∃ a b, listenSecret e t now l d y msg = .Commit a b :=
  ⟨_, _, rfl⟩

/-- A signature by an honest step is safe in every part. -/
theorem safe_signature {es : List Event} {q : Std.U64} {m a b : Term} (hm : m = .Commit a b)
    (h : DialSigned es q m ∨ ListenSigned es q m) :
    ∀ s ∈ parts (.Signature (.Key q) m), Safe es s := by
  intro s hs
  subst hm
  simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨fun _ h => by simp at h, fun q' m' h => by
      simp only [Term.Signature.injEq, Term.Key.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr h⟩
  · exact safe_plain (by simp) (by simp)

/-- Sending a message whose fields are safe keeps the invariant. -/
theorem inv_send (p : PTrace) (inv : Inv p) (m : Message)
    (hm : ∀ t ∈ fields m, ∀ s ∈ parts t, Safe p.events s) :
    Inv (psend p m) := by
  refine inv_of inv (fun e he => he) (fun t ht => ?_) (fun x hx => .inl hx)
  simp only [psend, base, List.mem_append] at ht
  rcases ht with h | h
  · exact .inl h
  · exact .inr (hm t h)

theorem listenStart_ok {e : Bool} {t : Term} {now : Std.U64} {w : rules.Window} {l : Std.U64}
    {d : Term} {y : Std.Usize} {msg : rules.Syn Term Term} {agreed : Term}
    {a : rules.SynAck Term Term Term}
    (h : listenStart e t now w l d y msg = .Ok (agreed, a)) :
    agreed = listenSecret e t now l d y msg ∧
    a = { time_ms := now, epk := .Ephemeral y 0#u64,
          sig := .Signature (.Key l) (listenSigned e t now l d y msg),
          confirmation := .Code (listenSecret e t now l d y msg) listenerTag } ∧
    verifies d (listenOpening e t l d msg) msg.sig = true := by
  unfold listenStart at h
  split_ifs at h with h1 h2 h3
  simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl, h2⟩

theorem dialEnd_ok {x : Std.Usize} {t l : Term} {w : rules.Window}
    {msg : rules.SynAck Term Term Term} {ack agreed : Term}
    (h : dialEnd x t l w msg = .Ok (ack, agreed)) :
    agreed = dialSecret x t msg ∧ ack = .Code (dialSecret x t msg) dialerTag ∧
    verifies l (dialSignedBack t msg) msg.sig = true ∧
    msg.confirmation = .Code (dialSecret x t msg) listenerTag := by
  unfold dialEnd at h
  by_cases h1 : inside w msg.time_ms <;> by_cases h2 : verifies l (dialSignedBack t msg) msg.sig
    <;> by_cases h3 : msg.confirmation = .Code (dialSecret x t msg) listenerTag <;>
    by_cases h4 : lowOrder msg.epk <;> simp [h1, h2, h3, h4] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl, h2, h3⟩

theorem inv_step (p : PTrace) (inv : Inv p) (a : Action) : Inv (pstep p a) := by
  cases a with
  | Fresh =>
    refine inv_of inv (fun e he => by simp [pstep, he]) (fun t ht => ?_)
      (fun x hx => .inl hx)
    simp only [pstep, base, List.mem_append, List.mem_singleton] at ht
    rcases ht with h | rfl
    · exact .inl h
    · exact .inr (safe_fresh _ _)
  | CompromiseKey q =>
    refine inv_of inv (fun e he => by simp [pstep, he]) (fun t ht => ?_)
      (fun x hx => .inl hx)
    simp only [pstep, base, List.mem_append, List.mem_singleton] at ht
    rcases ht with h | rfl
    · exact .inl h
    · refine .inr fun s hs => ?_
      simp [parts] at hs; subst hs
      exact ⟨fun q' h => by simp at h; subst h; simp [pstep], fun _ _ h => by simp at h⟩
  | CompromiseSession s =>
    simp only [pstep, pcompromise]
    split_ifs
    · exact inv
    split
    · rename_i d l x t st en hs
      refine inv_of inv (fun e he => by simp [he]) (fun t' ht => ?_) (fun x hx => .inl hx)
      simp only [base, List.mem_append, List.mem_singleton] at ht
      rcases ht with h | rfl
      · exact .inl h
      · exact .inr (safe_fresh _ _)
    · rename_i l d t hs
      obtain ⟨e, ns, now, y, msg, rfl⟩ := inv.sessions _ (List.mem_of_getElem? hs)
      refine inv_of inv (fun e he => by simp [he]) (fun t' ht => ?_) (fun x hx => .inl hx)
      simp only [base, List.mem_append, List.mem_singleton] at ht
      rcases ht with h | rfl
      · exact .inl h
      · exact .inr (safe_commit _ _ _)
    · exact inv
  | SendSyn t e g =>
    simp only [pstep]
    split
    · rename_i e' g' he hg
      refine inv_send p inv _ fun x hx => ?_
      simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact derive_safe p inv _ _ he
      · exact derive_safe p inv _ _ hg
    · exact inv
  | SendSynAck t e g c =>
    simp only [pstep]
    split
    · rename_i e' g' c' he hg hc
      refine inv_send p inv _ fun x hx => ?_
      simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact derive_safe p inv _ _ he
      · exact derive_safe p inv _ _ hg
      · exact derive_safe p inv _ _ hc
    · exact inv
  | SendAck c =>
    simp only [pstep]
    split
    · rename_i c' hc
      refine inv_send p inv _ fun x hx => ?_
      simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact derive_safe p inv _ _ hc
    · exact inv
  | Dial a =>
    obtain ⟨d, l, ns, e, now, st, en⟩ := a
    simp only [pstep, pdial]
    refine inv_of inv (fun e he => by simp [psend, he]) (fun t ht => ?_) (fun x hx => ?_)
    · simp only [psend, base, List.mem_append, fields, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      rcases ht with h | rfl | rfl
      · exact .inl h
      · exact .inr (safe_ephemeral _ _)
      · exact .inr (safe_signature rfl (.inl ⟨e, ns, now, l, p.fresh, by simp [psend], rfl⟩))
    · simp only [psend, List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact .inl h
      · exact .inr ⟨e, ns, now, rfl⟩
  | Listen a =>
    obtain ⟨l, d, ns, e, now, st, en, syn⟩ := a
    simp only [pstep, plisten]
    split
    · rename_i msg hm
      split
      · rename_i agreed a hr
        obtain ⟨rfl, rfl, -⟩ := listenStart_ok hr
        refine inv_of inv (fun e he => by simp [psend, he]) (fun t ht => ?_) (fun x hx => ?_)
        · simp only [psend, base, List.mem_append, fields, List.mem_cons, List.not_mem_nil,
            or_false] at ht
          rcases ht with h | rfl | rfl | rfl
          · exact .inl h
          · exact .inr (safe_ephemeral _ _)
          · exact .inr (safe_signature rfl (.inr ⟨e, ns, now, d, p.fresh, msg, by simp [psend], rfl⟩))
          · exact .inr (safe_code _ _ _)
        · simp only [psend, List.mem_append, List.mem_singleton] at hx
          rcases hx with h | rfl
          · exact .inl h
          · exact .inr ⟨e, ns, now, p.fresh, msg, rfl⟩
      · exact inv_of inv (fun e he => he) (fun t ht => .inl ht) (fun x hx => .inl hx)
    · exact inv
  | FinishDial s h =>
    simp only [pstep, pfinishDial]
    split_ifs
    · exact inv
    split
    · rename_i msg d l x t st en hm hs
      split
      · rename_i ack agreed hr
        obtain ⟨-, rfl, -, -⟩ := dialEnd_ok hr
        refine inv_of inv (fun e he => by simp [psend, he]) (fun t ht => ?_)
          (fun x hx => .inl hx)
        simp only [psend, base, List.mem_append, fields, List.mem_cons, List.not_mem_nil,
          or_false] at ht
        rcases ht with h | rfl
        · exact .inl h
        · exact .inr (safe_code _ _ _)
      · exact inv_of inv (fun e he => he) (fun t ht => .inl ht) (fun x hx => .inl hx)
    · exact inv
  | FinishListen s h =>
    simp only [pstep, pfinishListen]
    split_ifs
    · exact inv
    split
    · split
      · exact inv_of inv (fun e he => by simp [he]) (fun t ht => .inl ht) (fun x hx => .inl hx)
      · exact inv_of inv (fun e he => he) (fun t ht => .inl ht) (fun x hx => .inl hx)
    · exact inv

/-! ## The attacker knows what was sent -/

/-- The attacker knows every field of every message sent. -/
def Sent (p : PTrace) : Prop := ∀ m ∈ p.network, ∀ t ∈ fields m, t ∈ p.known

theorem sent_psend {p : PTrace} (h : Sent p) (m : Message) : Sent (psend p m) := by
  intro m' hm t ht
  simp only [psend, List.mem_append, List.mem_singleton] at hm ⊢
  rcases hm with hm | rfl
  · exact .inl (h m' hm t ht)
  · exact .inr ht

theorem sent_step (p : PTrace) (h : Sent p) (a : Action) : Sent (pstep p a) := by
  have grow : ∀ k, Sent { p with known := p.known ++ k } := fun k m hm t ht =>
    List.mem_append_left _ (h m hm t ht)
  cases a <;> simp only [pstep, pdial, plisten, pfinishDial, pfinishListen, pcompromise]
  all_goals (repeat' split)
  all_goals first
    | exact h
    | exact grow _
    | exact sent_psend h _

theorem prun_snoc (l : List Action) (a : Action) : prun (l ++ [a]) = pstep (prun l) a := by
  simp [prun, List.foldl_append]

theorem inv_prun (l : List Action) : Inv (prun l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨by simp [prun, empty, base], by simp [prun, empty]⟩
  | append_singleton l a ih =>
    rw [prun_snoc]
    exact inv_step _ ih a

theorem sent_prun (l : List Action) : Sent (prun l) := by
  induction l using List.reverseRecOn with
  | nil => intro m hm; simp [prun, empty] at hm
  | append_singleton l a ih =>
    rw [prun_snoc]
    exact sent_step _ ih a

end
end commonware_verification_sake.formal
