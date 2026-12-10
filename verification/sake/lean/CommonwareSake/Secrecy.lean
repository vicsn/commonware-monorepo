module
public import CommonwareSake.ListenerAuth
import CommonwareSake.Completion

/-! # Secrecy

What the attacker learns about secrets on every run. A fresh value that the attacker knows was
drawn, a shared secret that it reaches has a known fresh value, and a transcript ending in a shared
secret that it reaches leaked by a logged compromise or has a known fresh value in its secret.
Each fresh value belongs to one session at most; the attacker never knows a listener's, and knows
a dialer's only with a logged compromise of its session. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract formal.claims formal.claims.terms
@[expose] public section

/-! ## Secrets that the attacker reaches -/

/-- A fresh value, shared secret or exchange that the attacker may reach: one whose fresh value
it knows. -/
def Atom (known : List Term) (s : Term) : Prop :=
  (∀ n, s = .Fresh n → .Fresh n ∈ known) ∧
  (∀ a b, s = .Shared a b → .Fresh a ∈ known ∨ .Fresh b ∈ known) ∧
  (∀ n q, s = .Exchange n q → .Fresh n ∈ known)

/-- A term that the attacker may reach: an atom as above, and a transcript whose leak a
compromise logged or whose last packet the attacker may reach. -/
def Secret (es : List Event) (known : List Term) (s : Term) : Prop :=
  Atom known s ∧ ∀ a b, s = .Commit a b →
    (∃ o, Event.SessionCompromised o s ∈ es) ∨ Atom known b

theorem Atom.mono {l l' : List Term} (h : ∀ t ∈ l, t ∈ l') {s : Term} (hs : Atom l s) :
    Atom l' s := by
  obtain ⟨h1, h2, h3⟩ := hs
  exact ⟨fun n e => h _ (h1 n e), fun a b e => (h2 a b e).imp (h _) (h _),
    fun n q e => h _ (h3 n q e)⟩

theorem Secret.mono {es es' : List Event} {l l' : List Term} (he : ∀ e ∈ es, e ∈ es')
    (h : ∀ t ∈ l, t ∈ l') {s : Term} (hs : Secret es l s) : Secret es' l' s :=
  ⟨hs.1.mono h, fun a b e => (hs.2 a b e).imp (fun ⟨o, ho⟩ => ⟨o, he _ ho⟩) (Atom.mono h)⟩

/-- A term that is no fresh value, shared secret, exchange or transcript. -/
theorem secret_plain {es : List Event} {known : List Term} {s : Term} (h1 : ∀ n, s ≠ .Fresh n)
    (h2 : ∀ a b, s ≠ .Shared a b) (h3 : ∀ n q, s ≠ .Exchange n q)
    (h4 : ∀ a b, s ≠ .Commit a b) : Secret es known s :=
  ⟨⟨fun n e => absurd e (h1 n), fun a b e => absurd e (h2 a b), fun n q e => absurd e (h3 n q)⟩,
    fun a b e => absurd e (h4 a b)⟩

/-- The fresh value of a session: a dialer's ephemeral secret, or the listener's that its secret
transcript names. -/
def SecretOf : Session → Std.Usize → Prop
  | .Dialer _ _ x _ _ _, n => x = n
  | .Listener l d t, n => ∃ e ns now msg, t = listenSecret e (start ns e) now l (ident d) n msg

/-- What holds on every run about secrets. -/
structure SInv (p : PTrace) : Prop where
  /-- Every part of what the attacker knows may be reached. -/
  secret : ∀ t ∈ p.known, ∀ s ∈ parts t, Secret p.events p.known s
  /-- Every fresh value that the attacker knows was drawn. -/
  known_drawn : ∀ n, Term.Fresh n ∈ p.known → n.val < p.fresh.val
  /-- Every session's fresh value was drawn. -/
  session_drawn : ∀ q ∈ p.sessions, ∀ n, SecretOf q n → n.val < p.fresh.val
  /-- No two sessions share a fresh value. -/
  unique : ∀ i j (hi : i < p.sessions.length) (hj : j < p.sessions.length) n,
    SecretOf p.sessions[i] n → SecretOf p.sessions[j] n → i = j
  /-- The attacker knows a session's fresh value only from a dialer whose compromise was
  logged. -/
  leaked : ∀ q ∈ p.sessions, ∀ n, SecretOf q n → Term.Fresh n ∈ p.known →
    ∃ d l kept st en, q = .Dialer d l n kept st en ∧ Event.SessionCompromised d kept ∈ p.events
  /-- Every start of a dialer has its session. -/
  started : ∀ d l kept, Event.DialStarted d l kept ∈ p.events →
    ∃ x st en, Session.Dialer d l x kept st en ∈ p.sessions

/-- Everything the attacker derives may be reached in every part. -/
theorem derive_secret (p : PTrace) (sinv : SInv p) (r : Recipe) (t : Term)
    (h : pderive p.known r = some t) : ∀ s ∈ parts t, Secret p.events p.known s := by
  induction r generalizing t with
  | Name n | Version n | Label n | Time n | Identity n =>
    simp only [pderive, Option.some.injEq] at h; subst h
    intro s hs; simp [parts] at hs; subst hs
    exact secret_plain (by simp) (by simp) (by simp) (by simp)
  | Known n => exact sinv.secret t (List.mem_of_getElem? h)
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
    exact secret_plain (by simp) (by simp) (by simp) (by simp)
  | Sign k m ihk ihm =>
    simp only [pderive] at h
    split at h
    · rename_i k' m' hk hm
      simp only [Option.some.injEq] at h; subst h
      intro s hs
      simp only [parts, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact secret_plain (by simp) (by simp) (by simp) (by simp)
      · exact ihm _ hm s hs
    · simp at h
  | Ephemeral r ih =>
    simp only [pderive] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro s hs; simp [parts] at hs; subst hs
      exact secret_plain (by simp) (by simp) (by simp) (by simp)
    · simp at h
  | LowOrder raw =>
    simp only [pderive, Option.some.injEq] at h; subst h
    intro s hs; simp [parts] at hs; subst hs
    exact secret_plain (by simp) (by simp) (by simp) (by simp)
  | Encode r raw ih =>
    simp only [pderive] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro s hs; simp [parts] at hs; subst hs
      exact secret_plain (by simp) (by simp) (by simp) (by simp)
    · simp only [Option.some.injEq] at h; subst h
      intro s hs; simp [parts] at hs; subst hs
      exact secret_plain (by simp) (by simp) (by simp) (by simp)
    · simp at h
  | Shared a b iha ihb =>
    simp only [pderive] at h
    split at h
    · rename_i n q ha _
      split at h
      · simp at h
      simp only [Option.some.injEq] at h; subst h
      have hn : Term.Fresh n ∈ p.known :=
        (iha _ ha (.Fresh n) (by simp [parts])).1.1 n rfl
      intro s hs
      have hp : parts (dh n q) = [dh n q] := by
        unfold dh; split <;> (try split) <;> simp [parts]
      rw [hp] at hs; simp at hs; subst hs
      refine ⟨⟨fun m e => ?_, fun a b e => ?_, fun m q' e => ?_⟩, fun a b e => ?_⟩
      · unfold dh at e; split at e <;> (try split at e) <;> simp at e
      · unfold dh at e; split at e
        · split at e <;> simp only [Term.Shared.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
          · exact .inl hn
          · exact .inr hn
        · simp at e
      · unfold dh at e; split at e
        · split at e <;> simp at e
        · simp only [Term.Exchange.injEq] at e; obtain ⟨rfl, -⟩ := e; exact hn
      · unfold dh at e; split at e <;> (try split at e) <;> simp at e
    · simp at h
  | Commit a b iha ihb =>
    simp only [pderive] at h
    split at h
    · rename_i a' b' ha hb
      simp only [Option.some.injEq] at h; subst h
      intro s hs; simp [parts] at hs; subst hs
      refine ⟨⟨fun n e => by simp at e, fun _ _ e => by simp at e, fun _ _ e => by simp at e⟩,
        fun x y e => ?_⟩
      simp only [Term.Commit.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      exact .inr (ihb _ hb _ (mem_parts_self _)).1
    · simp at h
  | Code a b iha ihb =>
    simp only [pderive] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro s hs; simp [parts] at hs; subst hs
      exact secret_plain (by simp) (by simp) (by simp) (by simp)
    · simp at h

/-! ## Every action keeps the invariant -/

/-- A fresh value among new terms that may be reached in every part was known already. -/
theorem fresh_of_new {es : List Event} {known new : List Term}
    (hnew : ∀ t ∈ new, ∀ s ∈ parts t, Secret es known s) {n : Std.Usize}
    (h : Term.Fresh n ∈ known ++ new) : Term.Fresh n ∈ known := by
  rcases List.mem_append.mp h with h | h
  · exact h
  · exact (hnew _ h _ (mem_parts_self _)).1.1 n rfl

/-- An action that adds known terms and events but no session or fresh value keeps the
invariant if the terms it adds may be reached from what was known. -/
theorem sinv_grow {p q : PTrace} (sinv : SInv p) (new : List Term)
    (hk : q.known = p.known ++ new) (hs : q.sessions = p.sessions) (hf : q.fresh = p.fresh)
    (hev : ∀ e ∈ p.events, e ∈ q.events)
    (hstart : ∀ d l kept, Event.DialStarted d l kept ∈ q.events →
      Event.DialStarted d l kept ∈ p.events)
    (hnew : ∀ t ∈ new, ∀ s ∈ parts t, Secret q.events p.known s) : SInv q := by
  have sub : ∀ t ∈ p.known, t ∈ q.known := fun t ht => hk ▸ List.mem_append_left _ ht
  refine ⟨fun t ht s hst => ?_, fun n hn => ?_, fun x hx n hn => ?_,
    fun i j hi hj n h1 h2 => ?_, fun x hx n hn hl' => ?_, fun d l kept h => ?_⟩
  · rw [hk] at ht
    rcases List.mem_append.mp ht with h | h
    · exact (sinv.secret t h s hst).mono hev sub
    · exact (hnew t h s hst).mono (fun e he => he) sub
  · rw [hk] at hn; rw [hf]; exact sinv.known_drawn n (fresh_of_new hnew hn)
  · rw [hs] at hx; rw [hf]; exact sinv.session_drawn x hx n hn
  · simp only [hs] at hi hj h1 h2; exact sinv.unique i j hi hj n h1 h2
  · rw [hs] at hx; rw [hk] at hl'
    obtain ⟨d, l, kept, st, en, rfl, h⟩ := sinv.leaked x hx n hn (fresh_of_new hnew hl')
    exact ⟨d, l, kept, st, en, rfl, hev _ h⟩
  · rw [hs]; exact sinv.started d l kept (hstart d l kept h)

theorem sinv_send (p : PTrace) (sinv : SInv p) (m : Message)
    (hm : ∀ t ∈ fields m, ∀ s ∈ parts t, Secret p.events p.known s) : SInv (psend p m) :=
  sinv_grow sinv (fields m) rfl rfl rfl (fun _ he => he) (fun _ _ _ h => h) hm

theorem secret_code (es : List Event) (known : List Term) (a b : Term) :
    ∀ s ∈ parts (.Code a b), Secret es known s := by
  intro s hs; simp [parts] at hs; subst hs
  exact secret_plain (by simp) (by simp) (by simp) (by simp)

theorem sinv_finish_dial (p : PTrace) (sinv : SInv p) (s h : Std.Usize) :
    SInv (pfinishDial p s h) := by
  unfold pfinishDial
  split_ifs
  · exact sinv
  split
  · split
    · rename_i ack agreed hr
      obtain ⟨-, rfl, -, -⟩ := dialEnd_ok hr
      refine sinv_grow sinv (fields (.Ack _)) rfl rfl rfl (fun e he => by simp [psend, he])
        (fun d l k h => ?_) (fun t ht => ?_)
      · simpa [psend] using h
      · simp only [fields, List.mem_singleton] at ht; subst ht
        exact secret_code _ _ _ _
    · exact sinv_grow sinv [] (by simp) rfl rfl (fun _ he => he) (fun _ _ _ h => h) (by simp)
  · exact sinv

theorem sinv_finish_listen (p : PTrace) (sinv : SInv p) (s h : Std.Usize) :
    SInv (pfinishListen p s h) := by
  unfold pfinishListen
  split_ifs
  · exact sinv
  split
  · split
    · exact sinv_grow sinv [] (by simp) rfl rfl (fun e he => by simp [he])
        (fun d l k h => by simpa using h) (by simp)
    · exact sinv_grow sinv [] (by simp) rfl rfl (fun _ he => he) (fun _ _ _ h => h) (by simp)
  · exact sinv

theorem secret_fresh_known {es : List Event} {known : List Term} {n : Std.Usize}
    (h : Term.Fresh n ∈ known) : ∀ s ∈ parts (.Fresh n), Secret es known s := by
  intro s hs; simp [parts] at hs; subst hs
  exact ⟨⟨fun m e => by simp only [Term.Fresh.injEq] at e; subst e; exact h,
    fun _ _ e => by simp at e, fun _ _ e => by simp at e⟩, fun _ _ e => by simp at e⟩

theorem sinv_fresh (p : PTrace) (sinv : SInv p) (hf : p.fresh.val < Usize.max) :
    SInv { p with fresh := next p.fresh, known := p.known ++ [.Fresh p.fresh] } := by
  have hn := next_val _ hf
  have sub : ∀ t ∈ p.known, t ∈ p.known ++ [Term.Fresh p.fresh] :=
    fun t ht => List.mem_append_left _ ht
  refine ⟨fun t ht s hst => ?_, fun n hn' => ?_, fun x hx n h => ?_,
    fun i j hi hj n h1 h2 => sinv.unique i j hi hj n h1 h2, fun x hx n h hl => ?_,
    sinv.started⟩
  · simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with h | rfl
    · exact (sinv.secret t h s hst).mono (fun e he => he) sub
    · exact secret_fresh_known (by simp) s hst
  · simp only [List.mem_append, List.mem_singleton, Term.Fresh.injEq] at hn'
    rcases hn' with h | rfl
    · have := sinv.known_drawn n h; simp only [hn]; omega
    · simp only [hn]; omega
  · have := sinv.session_drawn x hx n h; simp only [hn]; omega
  · simp only [List.mem_append, List.mem_singleton, Term.Fresh.injEq] at hl
    rcases hl with hl | rfl
    · exact sinv.leaked x hx n h hl
    · have := sinv.session_drawn x hx _ h; omega

theorem sinv_key (p : PTrace) (sinv : SInv p) (q : Std.U64) :
    SInv { p with events := p.events ++ [.KeyCompromised q], known := p.known ++ [.Key q] } :=
  sinv_grow sinv [.Key q] rfl rfl rfl (fun e he => by simp [he])
    (fun d l kept h => by simpa using h) (fun t ht s hs => by
      simp only [List.mem_singleton] at ht; subst ht
      simp [parts] at hs; subst hs
      exact secret_plain (by simp) (by simp) (by simp) (by simp))

theorem sinv_compromise (p : PTrace) (inv : Inv p) (sinv : SInv p) (s : Std.Usize) :
    SInv (pcompromise p s) := by
  unfold pcompromise
  split_ifs
  · exact sinv
  split
  · rename_i d l x t st en hs
    have hmem := List.mem_of_getElem? hs
    have sub : ∀ u ∈ p.known, u ∈ p.known ++ [Term.Fresh x] :=
      fun u hu => List.mem_append_left _ hu
    have hev : ∀ e ∈ p.events, e ∈ p.events ++ [Event.SessionCompromised d t] :=
      fun e he => List.mem_append_left _ he
    refine ⟨fun u hu v hv => ?_, fun n hn => ?_, sinv.session_drawn,
      sinv.unique, fun y hy n h hl => ?_, fun d' l' kept h => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with h | rfl
      · exact (sinv.secret u h v hv).mono hev sub
      · exact secret_fresh_known (by simp) v hv
    · simp only [List.mem_append, List.mem_singleton, Term.Fresh.injEq] at hn
      rcases hn with h | rfl
      · exact sinv.known_drawn n h
      · exact sinv.session_drawn _ hmem _ rfl
    · simp only [List.mem_append, List.mem_singleton, Term.Fresh.injEq] at hl
      rcases hl with hl | rfl
      · obtain ⟨d', l', kept, st', en', rfl, hc⟩ := sinv.leaked y hy n h hl
        exact ⟨d', l', kept, st', en', rfl, by simp [hc]⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
        have hs' : s.val < p.sessions.length := by
          by_contra hc; simp [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hs
        have heq : p.sessions[s.val] = .Dialer d l n t st en := by
          simpa [List.getElem?_eq_getElem hs'] using hs
        have hsec : SecretOf p.sessions[s.val] n := by rw [heq]; rfl
        have := sinv.unique i s.val hi hs' n h hsec
        subst this
        exact ⟨d, l, t, st, en, heq, by simp⟩
    · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h
      exact sinv.started d' l' kept h
  · rename_i l d t hs
    have hmem := List.mem_of_getElem? hs
    obtain ⟨e, ns, now, y, msg, rfl⟩ := inv.sessions _ hmem
    refine sinv_grow sinv [listenSecret e (start ns e) now l (ident d) y msg] rfl rfl rfl
      (fun e he => by simp [he]) (fun d' l' k h => by simpa using h) (fun u hu v hv => ?_)
    simp only [List.mem_singleton] at hu; subst hu
    simp only [listenSecret, parts, List.mem_singleton] at hv; subst hv
    exact ⟨⟨fun _ e => by simp at e, fun _ _ e => by simp at e, fun _ _ e => by simp at e⟩,
      fun _ _ _ => .inl ⟨l, by simp [listenSecret]⟩⟩
  · exact sinv

theorem listenSecret_fresh {e e' : Bool} {t t' : Term} {now now' l l' : Std.U64}
    {d d' : Term} {y y' : Std.Usize} {msg msg' : rules.Syn Term Term}
    (h : listenSecret e t now l d y msg = listenSecret e' t' now' l' d' y' msg') : y = y' := by
  simp only [listenSecret, listenSigned, Term.Commit.injEq, Term.Ephemeral.injEq] at h
  exact h.1.2.1

/-- An action that adds one session with the next fresh value, events and known terms keeps the
invariant if the terms it adds may be reached from what was known. -/
theorem sinv_session {p q : PTrace} (sinv : SInv p) (hf : p.fresh.val < Usize.max)
    (x : Session) (hx : ∀ n, SecretOf x n → n = p.fresh) (new : List Term)
    (hk : q.known = p.known ++ new) (hs : q.sessions = p.sessions ++ [x])
    (hfr : q.fresh = next p.fresh) (hev : ∀ e ∈ p.events, e ∈ q.events)
    (hstart : ∀ d l kept, Event.DialStarted d l kept ∈ q.events →
      Event.DialStarted d l kept ∈ p.events ∨ ∃ y st en, x = .Dialer d l y kept st en)
    (hnew : ∀ t ∈ new, ∀ s ∈ parts t, Secret q.events p.known s) : SInv q := by
  have hn := next_val _ hf
  have sub : ∀ t ∈ p.known, t ∈ q.known := fun t ht => hk ▸ List.mem_append_left _ ht
  refine ⟨fun t ht s hst => ?_, fun n h => ?_, fun z hz n h => ?_,
    fun i j hi hj n h1 h2 => ?_, fun z hz n h hl2 => ?_, fun d l kept h => ?_⟩
  · rw [hk] at ht
    rcases List.mem_append.mp ht with h | h
    · exact (sinv.secret t h s hst).mono hev sub
    · exact (hnew t h s hst).mono (fun e he => he) sub
  · rw [hk] at h; rw [hfr, hn]; have := sinv.known_drawn n (fresh_of_new hnew h); omega
  · rw [hs] at hz; rw [hfr, hn]
    simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · have := sinv.session_drawn z hz n h; omega
    · rw [hx n h]; omega
  · simp only [hs, List.length_append, List.length_singleton] at hi hj
    simp only [hs] at h1 h2
    by_cases hi1 : i < p.sessions.length <;> by_cases hj1 : j < p.sessions.length
    · rw [List.getElem_append_left hi1] at h1; rw [List.getElem_append_left hj1] at h2
      exact sinv.unique i j hi1 hj1 n h1 h2
    · rw [List.getElem_append_left hi1] at h1
      rw [List.getElem_append_right (by omega)] at h2
      have h3 : SecretOf x n := by simpa [show j - p.sessions.length = 0 by omega] using h2
      have := sinv.session_drawn _ (List.getElem_mem hi1) n h1
      rw [hx n h3] at this; omega
    · rw [List.getElem_append_right (by omega)] at h1
      rw [List.getElem_append_left hj1] at h2
      have h3 : SecretOf x n := by simpa [show i - p.sessions.length = 0 by omega] using h1
      have := sinv.session_drawn _ (List.getElem_mem hj1) n h2
      rw [hx n h3] at this; omega
    · omega
  · rw [hs] at hz; rw [hk] at hl2
    have hl2 := fresh_of_new hnew hl2
    simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · obtain ⟨d, l, kept, st, en, rfl, hc⟩ := sinv.leaked z hz n h hl2
      exact ⟨d, l, kept, st, en, rfl, hev _ hc⟩
    · have := sinv.known_drawn n hl2; rw [hx n h] at this; omega
  · rw [hs]
    rcases hstart d l kept h with h | ⟨y, st, en, rfl⟩
    · obtain ⟨y, st, en, hm⟩ := sinv.started d l kept h
      exact ⟨y, st, en, by simp [hm]⟩
    · exact ⟨y, st, en, by simp⟩

theorem secret_ephemeral (es : List Event) (known : List Term) (n : Std.Usize) :
    ∀ s ∈ parts (.Ephemeral n 0#u64), Secret es known s := by
  intro s hs; simp [parts] at hs; subst hs
  exact secret_plain (by simp) (by simp) (by simp) (by simp)

/-- A signature of a transcript that ends in an ephemeral key may be reached in every part. -/
theorem secret_signature (es : List Event) (known : List Term) (k a : Term) (n : Std.Usize) :
    ∀ s ∈ parts (.Signature k (.Commit a (.Ephemeral n 0#u64))), Secret es known s := by
  intro s hs
  simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact secret_plain (by simp) (by simp) (by simp) (by simp)
  · refine ⟨⟨fun _ e => by simp at e, fun _ _ e => by simp at e, fun _ _ e => by simp at e⟩,
      fun _ b e => .inr ?_⟩
    simp only [Term.Commit.injEq] at e; obtain ⟨-, rfl⟩ := e
    exact ⟨fun _ e => by simp at e, fun _ _ e => by simp at e, fun _ _ e => by simp at e⟩

theorem sinv_dial (p : PTrace) (sinv : SInv p) (hf : p.fresh.val < Usize.max)
    (d l ns : Std.U64) (e : Bool) (now st en : Std.U64) :
    SInv (pdial p d l ns e now st en) := by
  refine sinv_session sinv hf (.Dialer d l p.fresh
    (dialKept e (start ns e) now d (ident l) p.fresh) st en) (fun n h => h.symm)
    (fields (.Syn ⟨now, .Ephemeral p.fresh 0#u64,
      .Signature (.Key d) (dialSigned e (start ns e) now d (ident l) p.fresh)⟩)) rfl rfl rfl
    (fun _ h => by simp [pdial, psend, h]) (fun d' l' k h => ?_) (fun t ht => ?_)
  · simp only [pdial, psend, List.mem_append, List.mem_singleton, Event.DialStarted.injEq] at h
    rcases h with h | ⟨rfl, rfl, rfl⟩
    · exact .inl h
    · exact .inr ⟨_, _, _, rfl⟩
  · simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact secret_ephemeral _ _ _
    · exact secret_signature _ _ _ _ _

theorem sinv_listen (p : PTrace) (sinv : SInv p) (hf : p.fresh.val < Usize.max)
    (l d ns : Std.U64) (e : Bool) (now st en : Std.U64) (syn : Std.Usize) :
    SInv (plisten p l d ns e now st en syn) := by
  unfold plisten
  split
  · rename_i msg hm
    dsimp only
    split
    · rename_i agreed a hr
      obtain ⟨rfl, rfl, -⟩ := listenStart_ok hr
      refine sinv_session sinv hf (.Listener l d
        (listenSecret e (start ns e) now l (ident d) p.fresh msg))
        (fun n ⟨_, _, _, _, h⟩ => (listenSecret_fresh h).symm) (fields (.SynAck _)) rfl rfl rfl
        (fun _ h => by simp [psend, h]) (fun d' l' k h => ?_) (fun t ht => ?_)
      · simp only [psend, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h
        exact .inl h
      · simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact secret_ephemeral _ _ _
        · exact secret_signature _ _ _ _ _
        · exact secret_code _ _ _ _
    · have hn := next_val _ hf
      refine ⟨sinv.secret, fun n h => ?_, fun z hz n h => ?_, sinv.unique,
        sinv.leaked, sinv.started⟩
      · have := sinv.known_drawn n h; simp only [hn]; omega
      · have := sinv.session_drawn z hz n h; simp only [hn]; omega
  · exact sinv

theorem sinv_step (p : PTrace) (inv : Inv p) (sinv : SInv p) (hf : p.fresh.val < Usize.max)
    (a : Action) : SInv (pstep p a) := by
  cases a with
  | Fresh => exact sinv_fresh p sinv hf
  | CompromiseKey q => exact sinv_key p sinv q
  | CompromiseSession s => exact sinv_compromise p inv sinv s
  | SendSyn t e g =>
    simp only [pstep]
    split
    · rename_i e' g' he hg
      refine sinv_send p sinv _ fun x hx => ?_
      simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact derive_secret p sinv _ _ he
      · exact derive_secret p sinv _ _ hg
    · exact sinv
  | SendSynAck t e g c =>
    simp only [pstep]
    split
    · rename_i e' g' c' he hg hc
      refine sinv_send p sinv _ fun x hx => ?_
      simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact derive_secret p sinv _ _ he
      · exact derive_secret p sinv _ _ hg
      · exact derive_secret p sinv _ _ hc
    · exact sinv
  | SendAck c =>
    simp only [pstep]
    split
    · rename_i c' hc
      refine sinv_send p sinv _ fun x hx => ?_
      simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact derive_secret p sinv _ _ hc
    · exact sinv
  | Dial a =>
    obtain ⟨d, l, ns, e, now, st, en⟩ := a
    exact sinv_dial p sinv hf d l ns e now st en
  | Listen a =>
    obtain ⟨l, d, ns, e, now, st, en, syn⟩ := a
    exact sinv_listen p sinv hf l d ns e now st en syn
  | FinishDial s h => exact sinv_finish_dial p sinv s h
  | FinishListen s h => exact sinv_finish_listen p sinv s h

theorem sinv_prun (l : List Action) (h : l.length ≤ Usize.max) : SInv (prun l) := by
  induction l using List.reverseRecOn with
  | nil =>
    exact ⟨by simp [prun, empty], by simp [prun, empty], by simp [prun, empty],
      by simp [prun, empty], by simp [prun, empty], by simp [prun, empty]⟩
  | append_singleton l a ih =>
    simp only [List.length_append, List.length_singleton] at h
    rw [prun_snoc]
    have hb := bounded_prun l (by omega) l.length (le_refl _)
    simp only [List.take_length] at hb
    exact sinv_step _ (inv_prun l) (ih (by omega)) (by have := hb.2.2.2.2.2; omega) a

/-! ## Events and the sessions that logged them -/

/-- Every finish of a dialer and every answer or finish of a listener was logged by a session
that is still listed, with the transcript that its step returned. -/
structure Links (p : PTrace) : Prop where
  /-- A dialer's finish. -/
  dial : ∀ d l t, Event.DialFinished d l t ∈ p.events →
    ∃ x kept st en msg, Session.Dialer d l x kept st en ∈ p.sessions ∧ t = dialSecret x kept msg
  /-- A listener's answer. -/
  answer : ∀ l d t, Event.ListenAnswered l d t ∈ p.events → Session.Listener l d t ∈ p.sessions
  /-- A listener's finish. -/
  listen : ∀ l d t, Event.ListenFinished l d t ∈ p.events → Session.Listener l d t ∈ p.sessions

theorem links_step (p : PTrace) (hk : Links p) (a : Action) : Links (pstep p a) := by
  have keep : ∀ q : PTrace, (∀ x ∈ p.sessions, x ∈ q.sessions) →
      (∀ d l t, Event.DialFinished d l t ∈ q.events → Event.DialFinished d l t ∈ p.events) →
      (∀ l d t, Event.ListenAnswered l d t ∈ q.events → Event.ListenAnswered l d t ∈ p.events) →
      (∀ l d t, Event.ListenFinished l d t ∈ q.events → Event.ListenFinished l d t ∈ p.events) →
      Links q := by
    intro q hs h1 h2 h3
    exact ⟨fun d l t h => by
        obtain ⟨x, kept, st, en, msg, hm, rfl⟩ := hk.dial d l t (h1 _ _ _ h)
        exact ⟨x, kept, st, en, msg, hs _ hm, rfl⟩,
      fun l d t h => hs _ (hk.answer l d t (h2 _ _ _ h)),
      fun l d t h => hs _ (hk.listen l d t (h3 _ _ _ h))⟩
  cases a with
  | Listen a =>
    obtain ⟨l, d, ns, e, now, st, en, syn⟩ := a
    simp only [pstep, plisten, psend]
    split
    · split
      · refine ⟨fun d' l' t h => ?_, fun l' d' t h => ?_, fun l' d' t h => ?_⟩
        · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h
          obtain ⟨x, kept, st', en', msg, hm, rfl⟩ := hk.dial d' l' t h
          exact ⟨x, kept, st', en', msg, by simp [hm], rfl⟩
        · simp only [List.mem_append, List.mem_singleton, Event.ListenAnswered.injEq] at h
          rcases h with h | ⟨rfl, rfl, rfl⟩
          · simp [hk.answer l' d' t h]
          · simp
        · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h
          simp [hk.listen l' d' t h]
      · exact keep _ (fun x hx => hx) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    · exact hk
  | FinishDial s h =>
    simp only [pstep, pfinishDial, psend]
    split_ifs
    · exact hk
    split
    · rename_i msg d l x t st en hm hs
      split
      · rename_i ack agreed hr
        obtain ⟨rfl, -⟩ := dialEnd_ok hr
        refine ⟨fun d' l' t' h' => ?_, fun l' d' t' h' => ?_, fun l' d' t' h' => ?_⟩
        · simp only [List.mem_append, List.mem_singleton, Event.DialFinished.injEq] at h'
          rcases h' with h' | ⟨rfl, rfl, rfl⟩
          · exact hk.dial d' l' t' h'
          · exact ⟨x, t, st, en, msg, List.mem_of_getElem? hs, rfl⟩
        · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h'
          exact hk.answer l' d' t' h'
        · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h'
          exact hk.listen l' d' t' h'
      · exact keep _ (fun x hx => hx) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    · exact hk
  | FinishListen s h =>
    simp only [pstep, pfinishListen]
    split_ifs
    · exact hk
    split
    · rename_i c l d t hm hs
      split
      · rename_i agreed hr
        rw [listenEnd_some hr]
        refine ⟨fun d' l' t' h' => ?_, fun l' d' t' h' => ?_, fun l' d' t' h' => ?_⟩
        · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h'
          exact hk.dial d' l' t' h'
        · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at h'
          exact hk.answer l' d' t' h'
        · simp only [List.mem_append, List.mem_singleton, Event.ListenFinished.injEq] at h'
          rcases h' with h' | ⟨rfl, rfl, rfl⟩
          · exact hk.listen l' d' t' h'
          · exact List.mem_of_getElem? hs
      · exact keep _ (fun x hx => hx) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    · exact hk
  | Dial a =>
    obtain ⟨d, l, ns, e, now, st, en⟩ := a
    exact keep _ (fun x hx => by simp [pstep, pdial, psend, hx])
      (fun _ _ _ h => by simpa [pstep, pdial, psend] using h)
      (fun _ _ _ h => by simpa [pstep, pdial, psend] using h)
      (fun _ _ _ h => by simpa [pstep, pdial, psend] using h)
  | _ =>
    simp only [pstep, pcompromise]
    repeat' split
    all_goals first
      | exact hk
      | exact keep _ (fun x hx => hx) (fun _ _ _ h => by simpa [psend] using h)
          (fun _ _ _ h => by simpa [psend] using h) (fun _ _ _ h => by simpa [psend] using h)

theorem links_prun (l : List Action) : Links (prun l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨by simp [prun, empty], by simp [prun, empty], by simp [prun, empty]⟩
  | append_singleton l a ih =>
    rw [prun_snoc]
    exact links_step _ ih a

/-! ## Secrecy of a transcript -/

/-- A listener's transcript that extends a dialer's kept one carries the dialer's ephemeral key. -/
theorem listen_extends_dial {e e' : Bool} {ns ns' now now' l d d' l' : Std.U64} {y x : Std.Usize}
    {msg : rules.Syn Term Term}
    (h : extendsB (listenSecret e (start ns e) now l (ident d) y msg)
      (dialKept e' (start ns' e') now' d' (ident l') x) = true) :
    msg.epk = .Ephemeral x 0#u64 := by
  cases e <;> cases e' <;>
    simp [extendsB, listenSecret, listenSigned, listenOpening, dialKept, dialSigned, start,
      ident] at h
  all_goals tauto

/-- The attacker computes a transcript whose last packet is the secret of a dialer's fresh value
and a listener's only if a compromise logged it, or the dialer's session was compromised. -/
theorem secret_core (p : PTrace) (sinv : SInv p) (S : Term) (x y : Std.Usize)
    (d l : Std.U64) (kept : Term) (st en : Std.U64)
    (hd : Session.Dialer d l x kept st en ∈ p.sessions)
    (l' d' : Std.U64) (t' : Term) (hq : Session.Listener l' d' t' ∈ p.sessions)
    (hy : SecretOf (.Listener l' d' t') y) (r : Recipe)
    (hr : pderive p.known r = some (.Commit S (dh x (.Ephemeral y 0#u64)))) :
    (∃ o, Event.SessionCompromised o (.Commit S (dh x (.Ephemeral y 0#u64))) ∈ p.events) ∨
      Event.SessionCompromised d kept ∈ p.events := by
  have hs := derive_secret p sinv r _ hr _ (mem_parts_self _)
  rcases hs.2 S _ rfl with ⟨o, h⟩ | hatom
  · exact .inl ⟨o, h⟩
  · have hleak : Term.Fresh x ∈ p.known ∨ Term.Fresh y ∈ p.known := by
      have := hatom.2.1
      simp only [dh] at this
      by_cases hxy : x ≤ y
      · simp only [hxy, ↓reduceIte] at this; exact this _ _ rfl
      · simp only [hxy, ↓reduceIte] at this; exact (this _ _ rfl).symm
    rcases hleak with hl | hl
    · obtain ⟨d', l', kept', st', en', heq, hc⟩ := sinv.leaked _ hd x rfl hl
      simp only [Session.Dialer.injEq] at heq
      obtain ⟨rfl, -, -, rfl, -, -⟩ := heq
      exact .inr hc
    · obtain ⟨_, _, _, _, _, heq, -⟩ := sinv.leaked _ hq y hy hl
      simp at heq

/-- What the statements accept instead of secrecy: a compromise of a session whose kept transcript
the transcript extends. -/
def SessionLeaked (es : List Event) (t : Term) : Prop :=
  ∃ o kept, Event.SessionCompromised o kept ∈ es ∧ extendsB t kept = true

theorem dialSecret_extends (x : Std.Usize) (kept : Term) (msg : rules.SynAck Term Term Term) :
    extendsB (dialSecret x kept msg) kept = true :=
  extendsB_commit _ (extendsB_commit _ (extendsB_commit _ (extendsB_self _)))

/-- No recipe computes a finished dialer's transcript, unless its listener's key leaked before
the finish or a session that the transcript extends was compromised. -/
theorem dialer_secret_prun (l : List Action) (hl : l.length ≤ Usize.max) (j : Nat)
    (hj : j < (prun l).events.length) (d lis : Std.U64) (t : Term)
    (he : (prun l).events[j] = .DialFinished d lis t) (r : Recipe)
    (hr : pderive (prun l).known r = some t) :
    (∃ i, ∃ hi : i < j, (prun l).events[i]'(by omega) = .KeyCompromised lis) ∨
      SessionLeaked (prun l).events t := by
  have inv := inv_prun l
  have sinv := sinv_prun l hl
  have hk := links_prun l
  obtain ⟨i, hi, hc⟩ := dial_auth_prun l j hj d lis t he
  rcases hc with hc | hc
  · have hans : Event.ListenAnswered lis d t ∈ (prun l).events := hc ▸ List.getElem_mem _
    have hfin : Event.DialFinished d lis t ∈ (prun l).events := he ▸ List.getElem_mem _
    have hls := hk.answer _ _ _ hans
    obtain ⟨e, ns, now, y, msgL, rfl⟩ := inv.sessions _ hls
    obtain ⟨x, kept, st, en, msg, hds, heq⟩ := hk.dial _ _ _ hfin
    have hepk : msg.epk = .Ephemeral y 0#u64 := by
      simp only [dialSecret, dialSignedBack, listenSecret, listenSigned, Term.Commit.injEq] at heq
      exact heq.1.2.symm
    have ht : listenSecret e (start ns e) now lis (ident d) y msgL =
        .Commit (dialSignedBack kept msg) (dh x (.Ephemeral y 0#u64)) := by
      rw [heq, dialSecret, hepk]
    rw [ht] at hr ⊢
    rcases secret_core _ sinv _ x y d lis kept st en hds lis d _ hls ⟨e, ns, now, msgL, rfl⟩ r hr
      with ⟨o, ho⟩ | ho
    · exact .inr ⟨o, _, ho, extendsB_self _⟩
    · refine .inr ⟨d, kept, ho, ?_⟩
      have := dialSecret_extends x kept msg
      rwa [dialSecret, hepk] at this
  · exact .inl ⟨i, hi, hc⟩

/-- No recipe computes a listener's secret transcript whose dialer started with it, unless a
session that the transcript extends was compromised. -/
theorem session_secret_prun (l : List Action) (hl : l.length ≤ Usize.max) (lis d : Std.U64)
    (t : Term) (hs : Session.Listener lis d t ∈ (prun l).sessions) (kept : Term)
    (hst : Event.DialStarted d lis kept ∈ (prun l).events) (hext : extendsB t kept = true)
    (r : Recipe) (hr : pderive (prun l).known r = some t) : SessionLeaked (prun l).events t := by
  have inv := inv_prun l
  have sinv := sinv_prun l hl
  obtain ⟨e, ns, now, y, msgL, rfl⟩ := inv.sessions _ hs
  obtain ⟨x, st, en, hds⟩ := sinv.started _ _ _ hst
  obtain ⟨e', ns', now', hkept⟩ := inv.sessions _ hds
  have hepk : msgL.epk = .Ephemeral x 0#u64 := by
    rw [hkept] at hext; exact listen_extends_dial hext
  have ht : listenSecret e (start ns e) now lis (ident d) y msgL =
      .Commit (listenSigned e (start ns e) now lis (ident d) y msgL) (dh x (.Ephemeral y 0#u64)) := by
    rw [listenSecret, hepk, dh_comm]
  rw [ht] at hr ⊢
  rcases secret_core _ sinv _ x y d lis kept st en hds lis d _ hs ⟨e, ns, now, msgL, rfl⟩ r hr
    with ⟨o, ho⟩ | ho
  · exact ⟨o, _, ho, extendsB_self _⟩
  · refine ⟨d, kept, ho, ?_⟩
    rw [← ht]; exact hext

/-- No recipe computes a finished listener's transcript, unless its dialer's key leaked before
the finish or a session that the transcript extends was compromised. -/
theorem listener_secret_prun (l : List Action) (hl : l.length ≤ Usize.max) (j : Nat)
    (hj : j < (prun l).events.length) (lis d : Std.U64) (t : Term)
    (he : (prun l).events[j] = .ListenFinished lis d t) (r : Recipe)
    (hr : pderive (prun l).known r = some t) :
    (∃ i, ∃ hi : i < j, (prun l).events[i]'(by omega) = .KeyCompromised d) ∨
      SessionLeaked (prun l).events t := by
  have hfin : Event.ListenFinished lis d t ∈ (prun l).events := he ▸ List.getElem_mem _
  have hs := (links_prun l).listen _ _ _ hfin
  obtain ⟨i, hi, hc⟩ := listen_auth_prun l j hj lis d t he
  generalize hev : (prun l).events[i]'(by omega) = ev at hc
  cases ev with
  | KeyCompromised q =>
    simp only [satisfiesB, decide_eq_true_eq] at hc
    subst hc
    exact .inl ⟨i, hi, hev⟩
  | DialStarted d' l' kept =>
    simp only [satisfiesB, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨h1, h2⟩, hext⟩ := hc
    rw [h1, h2] at hev
    exact .inr (session_secret_prun l hl lis d t hs kept (hev ▸ List.getElem_mem _) hext r hr)
  | _ => simp [satisfiesB] at hc

end
end commonware_verification_sake.formal
