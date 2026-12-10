module
public import CommonwareSake.Steps

/-! # Runs

What a run of `cryptography/src/handshake/sake/formal/environment/model/trace.rs` computes. A run is a fold of
`pstep` over the actions on `PTrace`, whose fields are the lists that the extracted `Trace`
holds; `execute_ok` equates the extracted `execute` with that fold. Checked; nothing here is
trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std CommonwareVerification
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract
@[expose] public section

/-! ## Vectors -/

/-- A Rust vector of the extraction. -/
abbrev RVec := alloc.vec.Vec

@[simp] theorem deref_val {α : Type} (v : RVec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem vec_index_ok {α : Type} (v : RVec α) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i =
      RustM.ok (v.val[i.val]) := by
  apply ok_of_spec
  rw [alloc.vec.Vec.index_slice_index]
  step*

theorem vec_push_ok {α : Type} (v : RVec α) (x : α) (h : v.val.length < Usize.max) :
    ∃ w : RVec α, alloc.vec.Vec.push v x = RustM.ok w ∧ w.val = v.val ++ [x] := by
  have hs := alloc.vec.Vec.push_spec v x h
  generalize alloc.vec.Vec.push v x = m at hs ⊢
  cases m with
  | ret w => exact ⟨w, rfl, by simpa using hs⟩
  | _ => simp_all

theorem slice_index_ok {α : Type} (v : Slice α) (i : Std.Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = RustM.ok (v.val[i.val]) := by
  apply ok_of_spec
  step*

theorem add_one_ok (i : Std.Usize) (h : i.val < Usize.max) :
    ∃ j : Std.Usize, i + 1#usize = RustM.ok j ∧ j.val = i.val + 1 := by
  have hs := Usize.add_spec (x := i) (y := 1#usize) (by simp; omega)
  generalize i + 1#usize = m at hs ⊢
  cases m with
  | ret j => exact ⟨j, rfl, by simpa using hs⟩
  | _ => simp_all

/-! ## The pure model -/

/-- The successor of a counter, which stays put at the largest one. -/
def next (n : Std.Usize) : Std.Usize :=
  if h : n.val < Usize.max then UScalar.ofNatCore (n.val + 1) (by scalar_tac) else n

theorem next_val (n : Std.Usize) (h : n.val < Usize.max) : (next n).val = n.val + 1 := by
  simp [next, h, UScalar.ofNatCore_val_eq]

theorem succ_eq_next (n : Std.Usize) (h : n.val < Usize.max) :
    n + 1#usize = RustM.ok (next n) := by
  obtain ⟨z, hz, hv⟩ := add_one_ok n h
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hv, next_val n h]

/-- The lists of a `Trace`. -/
structure PTrace where
  /-- Every term the attacker knows, in the order it learned them. -/
  known : List Term
  /-- Every message sent. -/
  network : List Message
  /-- Every event. -/
  events : List Event
  /-- Every session. -/
  sessions : List Session
  /-- The sessions taken. -/
  finished : List Std.Usize
  /-- The number of fresh values drawn. -/
  fresh : Std.Usize

/-- The lists of an extracted `Trace`. -/
def rep (w : Trace) : PTrace :=
  ⟨w.known.val, w.network.val, w.events.val, w.sessions.val,
    w.finished.val, w.fresh⟩

/-- The fields of a message, which the attacker learns when it is sent. -/
def fields : Message → List Term
  | .Syn m => [m.epk, m.sig]
  | .SynAck m => [m.epk, m.sig, m.confirmation]
  | .Ack c => [c]

/-- Send `m`: the attacker learns its fields, and a step may read it. -/
def psend (p : PTrace) (m : Message) : PTrace :=
  { p with known := p.known ++ fields m, network := p.network ++ [m] }

/-- The term that a recipe computes from the terms in `known`. -/
def pderive (known : List Term) : Recipe → Option Term
  | .Name n => some (.Name n)
  | .Version v => some (.Version v)
  | .Label l => some (.Label l)
  | .Time t => some (.Time t)
  | .Identity q => some (.Identity (.Key q))
  | .Known n => known[n.val]?
  | .Signed r =>
    match pderive known r with
    | some (.Signature _ m) => some m
    | _ => none
  | .IdentityOf r => (pderive known r).map .Identity
  | .Sign k m =>
    match pderive known k, pderive known m with
    | some k, some m => some (.Signature k m)
    | _, _ => none
  | .Ephemeral r =>
    match pderive known r with
    | some (.Fresh n) => some (.Ephemeral n 0#u64)
    | _ => none
  | .LowOrder raw => some (.LowOrder raw)
  | .Encode r raw =>
    match pderive known r with
    | some (.Ephemeral n _) => some (.Ephemeral n raw)
    | some (.LowOrder _) => some (.LowOrder raw)
    | _ => none
  | .Shared s q =>
    match pderive known s, pderive known q with
    | some (.Fresh n), some q => if lowOrder q then none else some (dh n q)
    | _, _ => none
  | .Commit t q =>
    match pderive known t, pderive known q with
    | some t, some q => some (.Commit t q)
    | _, _ => none
  | .Code t l =>
    match pderive known t, pderive known l with
    | some t, some l => some (.Code t l)
    | _, _ => none

theorem known_ok (k : Slice Term) (n : Std.Usize) :
    (if n < Slice.len k then do
        let t ← Slice.index_usize k n
        let t1 ← Term.Insts.CoreCloneClone.clone t
        RustM.ok (some t1)
      else RustM.ok none) = RustM.ok (k.val[n.val]?) := by
  by_cases hn : n.val < k.val.length
  · have hlt : n < Slice.len k := by scalar_tac
    simp only [hlt, ↓reduceIte, slice_index_ok _ _ hn, bind_ok, clone_ok,
      List.getElem?_eq_getElem hn]
  · have hlt : ¬ n < Slice.len k := by scalar_tac
    simp only [hlt, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_lt hn)]

theorem derive_ok (k : Slice Term) (r : Recipe) :
    formal.attacker.derive k r = RustM.ok (pderive k.val r) := by
  induction r <;> rw [formal.attacker.derive] <;>
    simp only [pderive, known_ok, formal.environment.model.symbolic.identity, bind_ok, *]
  all_goals
    repeat' split
    all_goals simp_all [lowOrder]
  all_goals first
    | (rename_i h; exact h _ rfl)
    | (rename_i h; exact absurd rfl (h _ _ rfl))
    | (rename_i h; exact absurd rfl (h _))

/-! ## The peers' steps -/

/-- The public identity of a participant. -/
abbrev ident (p : Std.U64) : Term := .Identity (.Key p)

/-- A dialer starts. -/
def pdial (p : PTrace) (dialer listener ns : Std.U64) (early : Bool) (now st en : Std.U64) :
    PTrace :=
  let x := p.fresh
  let kept := dialKept early (start ns early) now dialer (ident listener) x
  psend
    { p with
      fresh := next x
      events := p.events ++ [.DialStarted dialer listener kept]
      sessions := p.sessions ++ [.Dialer dialer listener x kept st en] }
    (.Syn
      { time_ms := now, epk := .Ephemeral x 0#u64,
        sig := .Signature (.Key dialer)
          (dialSigned early (start ns early) now dialer (ident listener) x) })

/-- A listener answers the `Syn` at position `syn`. -/
def plisten (p : PTrace) (listener dialer ns : Std.U64) (early : Bool) (now st en : Std.U64)
    (syn : Std.Usize) : PTrace :=
  match p.network[syn.val]? with
  | some (.Syn msg) =>
    let y := p.fresh
    let q := { p with fresh := next y }
    match listenStart early (start ns early) now ⟨st, en⟩ listener (ident dialer) y msg with
    | .Ok (t, a) =>
      psend { q with
        events := q.events ++ [.ListenAnswered listener dialer t]
        sessions := q.sessions ++ [.Listener listener dialer t] } (.SynAck a)
    | .Err _ => q
  | _ => p

/-- A dialer finishes session `s` with the `SynAck` at position `h`. -/
def pfinishDial (p : PTrace) (s h : Std.Usize) : PTrace :=
  if s ∈ p.finished then p else
  match p.network[h.val]?, p.sessions[s.val]? with
  | some (.SynAck msg), some (.Dialer d l x t st en) =>
    let q := { p with finished := p.finished ++ [s] }
    match dialEnd x t (ident l) ⟨st, en⟩ msg with
    | .Ok (ack, agreed) =>
      psend { q with events := q.events ++ [.DialFinished d l agreed] } (.Ack ack)
    | .Err _ => q
  | _, _ => p

/-- A listener finishes session `s` with the `Ack` at position `h`. -/
def pfinishListen (p : PTrace) (s h : Std.Usize) : PTrace :=
  if s ∈ p.finished then p else
  match p.network[h.val]?, p.sessions[s.val]? with
  | some (.Ack c), some (.Listener l d t) =>
    let q := { p with finished := p.finished ++ [s] }
    match listenEnd t c with
    | .some agreed => { q with events := q.events ++ [.ListenFinished l d agreed] }
    | .none => q
  | _, _ => p

/-- The attacker learns what session `s` keeps. -/
def pcompromise (p : PTrace) (s : Std.Usize) : PTrace :=
  if s ∈ p.finished then p else
  match p.sessions[s.val]? with
  | some (.Dialer d _ x t _ _) =>
    { p with
      events := p.events ++ [.SessionCompromised d t]
      known := p.known ++ [.Fresh x] }
  | some (.Listener l _ t) =>
    { p with
      events := p.events ++ [.SessionCompromised l t]
      known := p.known ++ [t] }
  | none => p

/-- One action. -/
def pstep (p : PTrace) : Action → PTrace
  | .Fresh => { p with fresh := next p.fresh, known := p.known ++ [.Fresh p.fresh] }
  | .CompromiseKey q =>
    { p with events := p.events ++ [.KeyCompromised q], known := p.known ++ [.Key q] }
  | .CompromiseSession s => pcompromise p s
  | .SendSyn t e g =>
    match pderive p.known e, pderive p.known g with
    | some e, some g => psend p (.Syn ⟨t, e, g⟩)
    | _, _ => p
  | .SendSynAck t e g c =>
    match pderive p.known e, pderive p.known g, pderive p.known c with
    | some e, some g, some c => psend p (.SynAck ⟨t, e, g, c⟩)
    | _, _, _ => p
  | .SendAck c =>
    match pderive p.known c with
    | some c => psend p (.Ack c)
    | none => p
  | .Dial ⟨d, l, ns, e, now, st, en⟩ => pdial p d l ns e now st en
  | .Listen ⟨l, d, ns, e, now, st, en, syn⟩ => plisten p l d ns e now st en syn
  | .FinishDial s h => pfinishDial p s h
  | .FinishListen s h => pfinishListen p s h

/-- The state before any action. -/
def empty : PTrace := ⟨[], [], [], [], [], 0#usize⟩

/-- The state after `actions`. -/
def prun (actions : List Action) : PTrace := actions.foldl pstep empty

/-! ## The extracted steps -/

/-- Every list of `w` and its fresh counter have room for one more action: three more known
terms, and one more entry in each other list. -/
def Room (w : Trace) : Prop :=
  w.known.val.length + 3 ≤ Usize.max ∧ w.network.val.length < Usize.max ∧
    w.events.val.length < Usize.max ∧ w.sessions.val.length < Usize.max ∧
    w.finished.val.length < Usize.max ∧ w.fresh.val < Usize.max

theorem taken_ok (f : Slice Std.Usize) (s i : Std.Usize) :
    formal.environment.model.trace.taken f s i = RustM.ok (decide (s ∈ f.val.drop i.val)) := by
  generalize hk : f.val.length - i.val = k
  induction k generalizing i with
  | zero =>
    rw [formal.environment.model.trace.taken]
    have hge : i ≥ Slice.len f := by scalar_tac
    have hle : f.val.length ≤ i.val := by omega
    simp [hge, hle]
  | succ k ih =>
    rw [formal.environment.model.trace.taken]
    have hlt : ¬ i ≥ Slice.len f := by scalar_tac
    have hi : i.val < f.val.length := by omega
    obtain ⟨j, hj, hv⟩ := add_one_ok i (by scalar_tac)
    have hdrop : f.val.drop i.val = f.val[i.val] :: f.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hi
    have hj' : j.val = i.val + 1 := hv
    simp only [hlt, ↓reduceIte, slice_index_ok _ _ hi, bind_ok, hj]
    rw [hdrop]
    by_cases he : f.val[i.val] = s
    · simp [he]
    · have hs : s ≠ f.val[i.val] := fun e => he e.symm
      simp only [he, ↓reduceIte, ih j (by omega), hj', List.mem_cons, hs, false_or]

theorem draw_trace_ok (w : Trace) (h : w.fresh.val < Usize.max) :
    formal.environment.model.trace.draw w = RustM.ok (w.fresh, { w with fresh := next w.fresh }) := by
  simp [formal.environment.model.trace.draw, succ_eq_next _ h]

theorem send_ok (w : Trace) (hk : w.known.val.length + 3 ≤ Usize.max)
    (hn : w.network.val.length < Usize.max) (m : Message) :
    ∃ w', formal.environment.model.trace.send w m = RustM.ok w' ∧ rep w' = psend (rep w) m := by
  obtain ⟨v, hv, hvv⟩ := vec_push_ok w.network m hn
  cases m with
  | Syn msg =>
    obtain ⟨k1, hk1, hkk1⟩ := vec_push_ok w.known msg.epk (by omega)
    obtain ⟨k2, hk2, hkk2⟩ := vec_push_ok k1 msg.sig (by rw [hkk1]; simp; omega)
    simp [formal.environment.model.trace.send, clone_ok, hk1, hk2, hv, rep, psend, fields, hkk1, hkk2, hvv]
  | SynAck msg =>
    obtain ⟨k1, hk1, hkk1⟩ := vec_push_ok w.known msg.epk (by omega)
    obtain ⟨k2, hk2, hkk2⟩ := vec_push_ok k1 msg.sig (by rw [hkk1]; simp; omega)
    obtain ⟨k3, hk3, hkk3⟩ := vec_push_ok k2 msg.confirmation (by rw [hkk2, hkk1]; simp; omega)
    simp [formal.environment.model.trace.send, clone_ok, hk1, hk2, hk3, hv, rep, psend, fields, hkk1, hkk2,
      hkk3, hvv]
  | Ack c =>
    obtain ⟨k1, hk1, hkk1⟩ := vec_push_ok w.known c (by omega)
    simp [formal.environment.model.trace.send, clone_ok, hk1, hv, rep, psend, fields, hkk1, hvv]

theorem dial_ok (w : Trace) (room : Room w) (d l ns : Std.U64) (e : Bool)
    (now st en : Std.U64) :
    ∃ w', formal.environment.model.trace.dial w ⟨d, l, ns, e, now, st, en⟩ = RustM.ok w' ∧
      rep w' = pdial (rep w) d l ns e now st en := by
  obtain ⟨hk, hn, he, hs, -, hx⟩ := room
  simp only [formal.environment.model.trace.dial, formal.environment.model.symbolic.identity, draw_trace_ok w hx, bind_ok,
    start_ok, dial_start_eq, clone_ok]
  obtain ⟨v, hv, hvv⟩ := vec_push_ok w.events
    (Event.DialStarted d l (dialKept e (start ns e) now d (ident l) w.fresh)) he
  obtain ⟨v1, hv1, hvv1⟩ := vec_push_ok w.sessions
    (Session.Dialer d l w.fresh (dialKept e (start ns e) now d (ident l) w.fresh) st en) hs
  obtain ⟨w', hw', hr⟩ := send_ok { w with fresh := next w.fresh, events := v, sessions := v1 }
    hk hn (Message.Syn ⟨now, .Ephemeral w.fresh 0#u64,
      .Signature (.Key d) (dialSigned e (start ns e) now d (ident l) w.fresh)⟩)
  refine ⟨w', by simp [hv, hv1, hw'], ?_⟩
  rw [hr]
  simp [rep, pdial, hvv, hvv1]

@[simp] theorem copy_syn_ok (m : rules.Syn Term Term) :
    formal.environment.model.trace.copy_syn m = RustM.ok m := by
  simp [formal.environment.model.trace.copy_syn]

@[simp] theorem copy_syn_ack_ok (m : rules.SynAck Term Term Term) :
    formal.environment.model.trace.copy_syn_ack m = RustM.ok m := by
  simp [formal.environment.model.trace.copy_syn_ack]

theorem listen_ok (w : Trace) (room : Room w) (l d ns : Std.U64) (e : Bool)
    (now st en : Std.U64) (syn : Std.Usize) :
    ∃ w', formal.environment.model.trace.listen w ⟨l, d, ns, e, now, st, en, syn⟩ = RustM.ok w' ∧
      rep w' = plisten (rep w) l d ns e now st en syn := by
  obtain ⟨hk, hn, he, hs, -, hx⟩ := room
  unfold formal.environment.model.trace.listen plisten
  by_cases hsyn : syn.val < w.network.val.length
  · have hlt : ¬ syn ≥ alloc.vec.Vec.len w.network := by scalar_tac
    simp only [hlt, ↓reduceIte, vec_index_ok _ _ hsyn, bind_ok]
    have hget : (rep w).network[syn.val]? = some (w.network.val[syn.val]) :=
      List.getElem?_eq_getElem hsyn
    rw [hget]
    generalize w.network.val[syn.val] = m
    cases m with
    | Syn msg =>
      simp only [copy_syn_ok, formal.environment.model.symbolic.identity, draw_trace_ok w hx, start_ok, bind_ok,
        listen_start_eq]
      simp only [ident]
      rcases hr : listenStart e (start ns e) now ⟨st, en⟩ l (.Identity (.Key d)) w.fresh msg with
        ⟨t, a⟩ | r
      · obtain ⟨v, hv, hvv⟩ := vec_push_ok w.events (Event.ListenAnswered l d t) he
        obtain ⟨v1, hv1, hvv1⟩ := vec_push_ok w.sessions (Session.Listener l d t) hs
        obtain ⟨w', hw', hr'⟩ := send_ok
          { w with fresh := next w.fresh, events := v, sessions := v1 } hk hn (.SynAck a)
        refine ⟨w', by simp [clone_ok, hv, hv1, hw', hr], ?_⟩
        rw [hr']
        simp [rep, hvv, hvv1, hr]
      · simp [rep, hr]
    | SynAck _ => simp
    | Ack _ => simp
  · have hge : syn ≥ alloc.vec.Vec.len w.network := by scalar_tac
    have hnone : (rep w).network[syn.val]? = none :=
      List.getElem?_eq_none (Nat.le_of_not_lt hsyn)
    simp [hge, hnone]

theorem finish_dial_ok (w : Trace) (room : Room w) (s h : Std.Usize) :
    ∃ w', formal.environment.model.trace.finish_dial w s h = RustM.ok w' ∧
      rep w' = pfinishDial (rep w) s h := by
  obtain ⟨hk, hn, he, -, hf, -⟩ := room
  unfold formal.environment.model.trace.finish_dial pfinishDial
  by_cases hh : h.val < w.network.val.length
  · by_cases hs : s.val < w.sessions.val.length
    · have hh' : ¬ h ≥ alloc.vec.Vec.len w.network := by scalar_tac
      have hs' : ¬ s ≥ alloc.vec.Vec.len w.sessions := by scalar_tac
      simp only [hh', hs', ↓reduceIte, taken_ok, deref_val, bind_ok]
      by_cases ht : s ∈ w.finished.val
      · simp [ht, rep]
      · simp only [vec_index_ok _ _ hh]
        have hgm : (rep w).network[h.val]? = some (w.network.val[h.val]) :=
          List.getElem?_eq_getElem hh
        have hgs : (rep w).sessions[s.val]? = some (w.sessions.val[s.val]) :=
          List.getElem?_eq_getElem hs
        have hft : s ∉ (rep w).finished := ht
        simp only [hft, ↓reduceIte]
        rw [hgm, hgs]
        generalize w.network.val[h.val] = m
        cases m with
        | SynAck msg =>
          simp only [copy_syn_ack_ok, bind_ok, vec_index_ok _ _ hs]
          generalize w.sessions.val[s.val] = q
          cases q with
          | Dialer d l x t st en =>
            obtain ⟨v, hv, hvv⟩ := vec_push_ok w.finished s hf
            rcases hr : dialEnd x t (ident l) ⟨st, en⟩ msg with ⟨ack, agreed⟩ | r
            · obtain ⟨v1, hv1, hvv1⟩ := vec_push_ok w.events (Event.DialFinished d l agreed) he
              obtain ⟨w', hw', hr'⟩ := send_ok { w with events := v1, finished := v } hk hn
                (.Ack ack)
              refine ⟨w', by simp [ht, clone_ok, hv, formal.environment.model.symbolic.identity, dial_end_eq, hr, hv1,
                hw'], ?_⟩
              rw [hr']
              dsimp only
              rw [hr]
              simp [rep, hvv, hvv1]
            · simp [ht, clone_ok, hv, formal.environment.model.symbolic.identity, dial_end_eq, hr, rep, hvv]
          | Listener _ _ _ => simp
        | Syn _ => simp
        | Ack _ => simp
    · have hle : w.sessions.val.length ≤ s.val := Nat.le_of_not_lt hs
      have hnone : (rep w).sessions[s.val]? = none := List.getElem?_eq_none hle
      have hge : s ≥ alloc.vec.Vec.len w.sessions := by scalar_tac
      have hh' : ¬ h ≥ alloc.vec.Vec.len w.network := by scalar_tac
      by_cases ht : s ∈ (rep w).finished <;> simp [ht, hge, hh', hnone]
  · have hle : w.network.val.length ≤ h.val := Nat.le_of_not_lt hh
    have hnone : (rep w).network[h.val]? = none := List.getElem?_eq_none hle
    have hge : h ≥ alloc.vec.Vec.len w.network := by scalar_tac
    by_cases ht : s ∈ (rep w).finished <;> simp [ht, hge, hnone]

theorem finish_listen_ok (w : Trace) (room : Room w) (s h : Std.Usize) :
    ∃ w', formal.environment.model.trace.finish_listen w s h = RustM.ok w' ∧
      rep w' = pfinishListen (rep w) s h := by
  obtain ⟨-, -, he, -, hf, -⟩ := room
  unfold formal.environment.model.trace.finish_listen pfinishListen
  by_cases hh : h.val < w.network.val.length
  · by_cases hs : s.val < w.sessions.val.length
    · have hh' : ¬ h ≥ alloc.vec.Vec.len w.network := by scalar_tac
      have hs' : ¬ s ≥ alloc.vec.Vec.len w.sessions := by scalar_tac
      simp only [hh', hs', ↓reduceIte, taken_ok, deref_val, bind_ok]
      by_cases ht : s ∈ w.finished.val
      · simp [ht, rep]
      · simp only [vec_index_ok _ _ hh]
        have hgm : (rep w).network[h.val]? = some (w.network.val[h.val]) :=
          List.getElem?_eq_getElem hh
        have hgs : (rep w).sessions[s.val]? = some (w.sessions.val[s.val]) :=
          List.getElem?_eq_getElem hs
        have hft : s ∉ (rep w).finished := ht
        simp only [hft, ↓reduceIte]
        rw [hgm, hgs]
        generalize w.network.val[h.val] = m
        cases m with
        | Ack c =>
          simp only [clone_ok, bind_ok, vec_index_ok _ _ hs]
          generalize w.sessions.val[s.val] = q
          cases q with
          | Listener l d t =>
            obtain ⟨v, hv, hvv⟩ := vec_push_ok w.finished s hf
            rcases hr : listenEnd t c with _ | agreed
            · simp [ht, hv, listen_end_eq, hr, rep, hvv]
            · obtain ⟨v1, hv1, hvv1⟩ := vec_push_ok w.events (Event.ListenFinished l d agreed) he
              simp [ht, hv, listen_end_eq, hr, hv1, rep, hvv, hvv1]
          | Dialer _ _ _ _ _ _ => simp
        | Syn _ => simp
        | SynAck _ => simp
    · have hle : w.sessions.val.length ≤ s.val := Nat.le_of_not_lt hs
      have hnone : (rep w).sessions[s.val]? = none := List.getElem?_eq_none hle
      have hge : s ≥ alloc.vec.Vec.len w.sessions := by scalar_tac
      have hh' : ¬ h ≥ alloc.vec.Vec.len w.network := by scalar_tac
      by_cases ht : s ∈ (rep w).finished <;> simp [ht, hge, hh', hnone]
  · have hle : w.network.val.length ≤ h.val := Nat.le_of_not_lt hh
    have hnone : (rep w).network[h.val]? = none := List.getElem?_eq_none hle
    have hge : h ≥ alloc.vec.Vec.len w.network := by scalar_tac
    by_cases ht : s ∈ (rep w).finished <;> simp [ht, hge, hnone]

theorem compromise_ok (w : Trace) (room : Room w) (s : Std.Usize) :
    ∃ w', formal.environment.model.trace.compromise_session w s = RustM.ok w' ∧
      rep w' = pcompromise (rep w) s := by
  obtain ⟨hk, -, he, -, -, -⟩ := room
  unfold formal.environment.model.trace.compromise_session pcompromise
  by_cases hs : s.val < w.sessions.val.length
  · have hs' : ¬ s ≥ alloc.vec.Vec.len w.sessions := by scalar_tac
    simp only [hs', ↓reduceIte, taken_ok, deref_val, bind_ok]
    by_cases ht : s ∈ w.finished.val
    · simp [ht, rep]
    · simp only [vec_index_ok _ _ hs]
      have hgs : (rep w).sessions[s.val]? = some (w.sessions.val[s.val]) :=
        List.getElem?_eq_getElem hs
      have hft : s ∉ (rep w).finished := ht
      simp only [hft, ↓reduceIte]
      rw [hgs]
      generalize w.sessions.val[s.val] = q
      cases q with
      | Dialer d l x t st en =>
        obtain ⟨v, hv, hvv⟩ := vec_push_ok w.events (Event.SessionCompromised d t) he
        obtain ⟨v1, hv1, hvv1⟩ := vec_push_ok w.known (Term.Fresh x) (by omega)
        simp [ht, clone_ok, hv, hv1, rep, hvv, hvv1]
      | Listener l d t =>
        obtain ⟨v, hv, hvv⟩ := vec_push_ok w.events (Event.SessionCompromised l t) he
        obtain ⟨v1, hv1, hvv1⟩ := vec_push_ok w.known t (by omega)
        simp [ht, clone_ok, hv, hv1, rep, hvv, hvv1]
  · have hle : w.sessions.val.length ≤ s.val := Nat.le_of_not_lt hs
    have hnone : (rep w).sessions[s.val]? = none := List.getElem?_eq_none hle
    have hge : s ≥ alloc.vec.Vec.len w.sessions := by scalar_tac
    by_cases ht : s ∈ (rep w).finished <;> simp [ht, hge, hnone]

theorem step_ok (w : Trace) (room : Room w) (a : Action) :
    ∃ w', formal.environment.model.trace.step w a = RustM.ok w' ∧ rep w' = pstep (rep w) a := by
  have room' := room
  obtain ⟨hk, hn, he, -, -, hx⟩ := room'
  cases a with
  | Fresh =>
    obtain ⟨v, hv, hvv⟩ := vec_push_ok w.known (Term.Fresh w.fresh) (by omega)
    simp [formal.environment.model.trace.step, draw_trace_ok w hx, hv, rep, pstep, hvv]
  | CompromiseKey q =>
    obtain ⟨v, hv, hvv⟩ := vec_push_ok w.events (Event.KeyCompromised q) he
    obtain ⟨v1, hv1, hvv1⟩ := vec_push_ok w.known (Term.Key q) (by omega)
    simp [formal.environment.model.trace.step, hv, hv1, rep, pstep, hvv, hvv1]
  | CompromiseSession s => exact compromise_ok w room s
  | SendSyn t e g =>
    simp only [formal.environment.model.trace.step, derive_ok, bind_ok, pstep, deref_val]
    rcases he' : pderive (rep w).known e with _ | e' <;>
      rcases hg : pderive (rep w).known g with _ | g'
    all_goals try simp_all [rep]
    exact send_ok w hk hn _
  | SendSynAck t e g c =>
    simp only [formal.environment.model.trace.step, derive_ok, bind_ok, pstep, deref_val]
    rcases he' : pderive (rep w).known e with _ | e' <;>
      rcases hg : pderive (rep w).known g with _ | g' <;>
      rcases hc : pderive (rep w).known c with _ | c'
    all_goals try simp_all [rep]
    exact send_ok w hk hn _
  | SendAck c =>
    simp only [formal.environment.model.trace.step, derive_ok, bind_ok, pstep, deref_val]
    rcases hc : pderive (rep w).known c with _ | c'
    all_goals try simp_all [rep]
    exact send_ok w hk hn _
  | Dial a =>
    obtain ⟨d, l, ns, e, now, st, en⟩ := a
    exact dial_ok w room d l ns e now st en
  | Listen a =>
    obtain ⟨l, d, ns, e, now, st, en, syn⟩ := a
    exact listen_ok w room l d ns e now st en syn
  | FinishDial s h => exact finish_dial_ok w room s h
  | FinishListen s h => exact finish_listen_ok w room s h

/-! ## Runs -/

/-- `q` has at most three more known terms than `p`, at most one more entry in each other list,
and at most one more fresh value. -/
def Grow (p q : PTrace) : Prop :=
  q.known.length ≤ p.known.length + 3 ∧ q.network.length ≤ p.network.length + 1 ∧
    q.events.length ≤ p.events.length + 1 ∧ q.sessions.length ≤ p.sessions.length + 1 ∧
    q.finished.length ≤ p.finished.length + 1 ∧ (q.fresh = p.fresh ∨ q.fresh = next p.fresh)

theorem pstep_grow (p : PTrace) (a : Action) : Grow p (pstep p a) := by
  cases a <;>
    simp only [pstep, pdial, plisten, pfinishDial, pfinishListen, pcompromise, psend] <;>
    (repeat' split) <;> simp [Grow, fields]

/-- `p` has at most `3 * k` known terms, and every other list of `p` and its fresh counter are
at most `k`. -/
def Bounded (p : PTrace) (k : Nat) : Prop :=
  p.known.length ≤ 3 * k ∧ p.network.length ≤ k ∧ p.events.length ≤ k ∧
    p.sessions.length ≤ k ∧ p.finished.length ≤ k ∧ p.fresh.val ≤ k

theorem bounded_step (p : PTrace) (a : Action) (k : Nat) (h : Bounded p k)
    (hk : k < Usize.max) : Bounded (pstep p a) (k + 1) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := pstep_grow p a
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  rcases g6 with g6 | g6 <;> rw [g6]
  · omega
  · rw [next_val _ (by omega)]; omega

theorem room_of_bounded (w : Trace) (k : Nat) (h : Bounded (rep w) k)
    (hk : 3 * k + 3 ≤ Usize.max) : Room w := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h
  simp only [rep] at b1 b2 b3 b4 b5 b6
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem prun_take_succ (l : List Action) (i : Nat) (h : i < l.length) :
    prun (l.take (i + 1)) = pstep (prun (l.take i)) l[i] := by
  simp only [prun, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem bounded_prun (l : List Action) (h : l.length ≤ Usize.max) :
    ∀ i ≤ l.length, Bounded (prun (l.take i)) i := by
  intro i hi
  induction i with
  | zero => simp [prun, empty, Bounded]
  | succ i ih =>
    rw [prun_take_succ l i (by omega)]
    exact bounded_step _ _ _ (ih (by omega)) (by omega)

theorem execute_loop_ok (actions : Slice Action) (hl : 3 * actions.val.length ≤ Usize.max)
    (w : Trace) (i : Std.Usize) (hi : i.val ≤ actions.val.length)
    (hw : rep w = prun (actions.val.take i.val)) :
    ∃ w', formal.environment.model.trace.execute_loop actions w i = RustM.ok w' ∧
      rep w' = prun actions.val := by
  generalize hk : actions.val.length - i.val = k
  induction k generalizing w i with
  | zero =>
    have heq : i.val = actions.val.length := by omega
    refine ⟨w, ?_, by rw [hw, heq, List.take_length]⟩
    rw [formal.environment.model.trace.execute_loop]
    have hge : ¬ i < Slice.len actions := by scalar_tac
    simp [hge]
  | succ k ih =>
    have hlt : i.val < actions.val.length := by omega
    have room : Room w :=
      room_of_bounded w i.val (hw ▸ bounded_prun actions.val (by omega) i.val hi) (by omega)
    obtain ⟨w1, hw1, hrep⟩ := step_ok w room actions.val[i.val]
    obtain ⟨j, hj, hv⟩ := add_one_ok i (by have := actions.property; scalar_tac)
    have hjv : j.val = i.val + 1 := hv
    obtain ⟨w', h', hr'⟩ := ih w1 j (by omega) (by rw [hjv, prun_take_succ _ _ hlt, hrep, hw])
      (by omega)
    refine ⟨w', ?_, hr'⟩
    rw [formal.environment.model.trace.execute_loop]
    have hlt' : i < Slice.len actions := by scalar_tac
    simp [hlt', slice_index_ok _ _ hlt, hw1, hj, h']

theorem execute_ok (actions : Slice Action) (hl : 3 * actions.val.length ≤ Usize.max) :
    ∃ w, formal.environment.model.trace.execute actions = RustM.ok w ∧ rep w = prun actions.val := by
  unfold formal.environment.model.trace.execute
  exact execute_loop_ok actions hl _ 0#usize (by simp) (by simp [rep, prun, empty])

/-- `too_long` of the claims, which excludes runs whose known terms a vector cannot hold. -/
theorem too_long_ok (actions : Slice Action) :
    formal.claims.terms.too_long actions =
      RustM.ok (decide (Usize.max / 3 < actions.val.length)) := by
  apply ok_of_spec
  unfold formal.claims.terms.too_long
  step*

end
end commonware_verification_sake.formal
