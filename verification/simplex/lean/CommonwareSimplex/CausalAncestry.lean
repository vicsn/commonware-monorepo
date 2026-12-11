import CommonwareSimplex.Ancestry

/-! # Causal rotating histories

Proves `causal_rotating_prefix` of
`consensus/src/simplex/formal/claims.rs`.
Checked; nothing here is trusted.
-/

open Aeneas Aeneas.Std commonware_verification_simplex formal formal.claims formal.environment.model

namespace CommonwareSimplex.CausalAncestry
open history

private theorem result_of {r : Result α} {P : α → Prop} (h : r ⦃ v => P v ⦄) :
    ∃ x, r = .ok x ∧ P x := by cases r <;> simp_all

private def Locked (a b : Vote) : Prop :=
  match a, b with
  | .Notarize, .Notarize | .Finalize, .Finalize | .Finalize, .Nullify | .Nullify, .Finalize => True
  | _, _ => False

private def Missing (a : Demand) : Prop := a.ready = none ∧ a.vote ≠ .Nullify

private theorem recognized (d : Demand) (x : Attempt) :
    ∃ b, matches_receipt d x = .ok b := by
  cases h : d.subject <;> cases k : x.observed <;>
    simp [matches_receipt, h, k, slot_core.Slot.new, slot_core.Slot.update_certificate,
      slot_core.Slot.finalize_candidate, slot_core.Slot.has_unequivocated_proposal, signing.Signing.new,
      signing.Signing.reserve_finalize, signing.Decision.is_pending, core.option.Option.is_some] <;>
    split_ifs <;> simp_all <;> scalar_tac

private theorem subject_total (a b : Option Header) :
    ∃ z, signed_subject a b = .ok z := by
  cases a <;> cases b <;> simp [signed_subject] <;> split_ifs <;> simp_all <;> scalar_tac

private theorem eligible_spec (d : Demand) (o : Option Attempt) (f : Bool) :
    ∃ b, eligible d o f = .ok b ∧ (Missing d → f = false → b = false) := by
  cases o with
  | none => exact ⟨false, rfl, by simp⟩
  | some x =>
    obtain ⟨z, hz⟩ := recognized d x
    obtain ⟨z', he⟩ := subject_total d.subject x.signed
    cases z' <;> cases v : d.vote <;> cases r : d.ready <;> cases f <;>
      simp [eligible, enabled, Missing, v, r, hz, he] <;>
      split_ifs <;> simp_all <;> omega

private theorem reservations_spec (a b : Vote) (l r same faulty first : Bool) :
    ∃ x y, reservations a b l r same faulty first = .ok (x,y) ∧
      (x = true → l = true) ∧ (y = true → r = true) ∧
      (same = false → Locked a b → faulty = false → x = true → y = false) := by
  cases l <;> cases r <;> cases same <;> cases faulty <;> simp [reservations] <;>
    cases first <;> cases a <;> cases b <;> simp [BuiltinClone, candidate, Locked, signing.Signing.new, signing.Signing.reserve_notarize, signing.Signing.can_notarize, signing.Decision.is_nullify, signing.Decision.is_finalize, signing.Decision.is_pending, signing.Signing.reserve_finalize, signing.Signing.reserve_nullify, slot_core.Slot.new, slot_core.Slot.update_certificate, slot_core.Slot.finalize_candidate, slot_core.Slot.has_unequivocated_proposal, core.option.Option.is_some]

private theorem issued_spec (s : Shares) (a b : Demand) (same faulty : Bool) :
    ∃ x y, issued s a b same faulty = .ok (x,y) ∧
      (Missing a → faulty = false → x = false) ∧ (Missing b → faulty = false → y = false) ∧
      (same = false → Locked a.vote b.vote → faulty = false → x = true → y = false) := by
  obtain ⟨l, el, hl⟩ := eligible_spec a s.left faulty
  obtain ⟨r, er, hr⟩ := eligible_spec b s.right faulty
  have aux (first : Bool) : ∃ x y, reservations a.vote b.vote l r same faulty first = .ok (x,y) ∧
      (Missing a → faulty = false → x = false) ∧ (Missing b → faulty = false → y = false) ∧
      (same = false → Locked a.vote b.vote → faulty = false → x = true → y = false) := by
    obtain ⟨x,y,e,h,k,q⟩ := reservations_spec a.vote b.vote l r same faulty first
    exact ⟨x,y,e,by grind,by grind,q⟩
  unfold issued
  simp only [el, er, bind_ok, bind_tc_ok]
  cases s.left with
  | none => simpa only [bind_ok, bind_tc_ok] using aux false
  | some left =>
    cases s.right with
    | none => simpa only [bind_ok, bind_tc_ok] using aux false
    | some right =>
      by_cases first : left.issued ≤ right.issued
      · simpa only [if_pos first, bind_ok, bind_tc_ok] using aux true
      · simpa only [if_neg first, bind_ok, bind_tc_ok] using aux false

private theorem increment (x : U64) (b : Bool) (h : x.val < U64.max) :
    ∃ y : U64, x + UScalar.cast_fromBool .U64 b = Result.ok y ∧ y.val = x.val + b.toNat := by
  have hb := UScalar.cast_fromBool_bound_eq .U64 b
  have hs := U64.add_spec (x := x) (y := UScalar.cast_fromBool .U64 b) (by omega)
  cases he : x + UScalar.cast_fromBool .U64 b <;> simp_all

private def Bounds (a b : Demand) (same : Bool) (i : Nat) (t : Totals) : Prop :=
  t.left.val ≤ i ∧ t.right.val ≤ i ∧ t.faults.val ≤ i ∧
    (Missing a → t.left.val ≤ t.faults.val) ∧
    (Missing b → t.right.val ≤ t.faults.val) ∧
    (same = false → Locked a.vote b.vote → t.left.val + t.right.val ≤ i + t.faults.val)

private theorem increment_bounds (a b : Demand) (same : Bool) (i : Nat) (t t' : Totals)
    (valid : Bounds a b same i t) (x y f : Bool)
    (hx : Missing a → f = false → x = false) (hy : Missing b → f = false → y = false)
    (hd : same = false → Locked a.vote b.vote → f = false → x = true → y = false)
    (vl : t'.left.val = t.left.val + x.toNat)
    (vr : t'.right.val = t.right.val + y.toNat)
    (vf : t'.faults.val = t.faults.val + f.toNat) :
    Bounds a b same (i + 1) t' := by
  obtain ⟨_,_,_,hl,hr,hs⟩ := valid
  cases x <;> cases y <;> cases f <;>
    simp_all [Bounds] <;> (repeat' constructor) <;> intros <;> grind

private def Admitted (a b : Demand) (same x y : Bool) : Prop :=
  (Missing a → x = false) ∧ (Missing b → y = false) ∧
  (same = false → Locked a.vote b.vote → x = true → y = false)

private def WellFormed (h : History) (upto : U64) : Prop :=
  h.left.view.val ≤ upto.val ∧ h.right.view.val ≤ upto.val ∧
  (h.left.sealed = true → h.left.linked = true) ∧
  (h.right.sealed = true → h.right.linked = true) ∧
  (h.left.linked = true → h.right.linked = true →
    (h.left.sealed = true ∨ h.right.sealed = true ∨ h.left.view = h.right.view) → h.equal = true)

private def Extends (head : Head) (v : U64) (node : Option Build)
    (n d : Bool) (out : Head) : Prop :=
  (head.sealed = true → out = head) ∧
  (out.linked = true → head.linked = true) ∧
  (out.sealed = true → out.linked = true) ∧
  (head.sealed = false → out.linked = true →
    match node with
    | none => d = true ∧ out.view = head.view ∧ out.sealed = false
    | some p => n = true ∧ p.header.parent = head.view ∧ out.view = v ∧ (out.sealed = true → d = true)) ∧
  (out.view = head.view ∨ out.view = v)

private theorem tally_spec (voters : Slice Voter) (a b : Demand) (same notarize : Bool)
    (fit : voters.length ≤ U64.max) (l r f : U64) (i : Usize) (hi : i.val ≤ voters.length)
    (valid : Bounds a b same i.val ⟨l,r,f⟩) :
    ∃ l' r' f', tally_loop voters a b same notarize l r f i = .ok (l',r',f') ∧
      Bounds a b same voters.length ⟨l',r',f'⟩ := by
  rw [tally_loop]
  split
  next guard =>
    have lt : i.val < voters.length := guard
    obtain ⟨v, ev, _⟩ := result_of (Slice.index_usize_spec voters i lt)
    let shares := if notarize then v.notarize else v.decision
    obtain ⟨x,y,ex,hx,hy,hd⟩ := issued_spec shares a b same v.faulty
    obtain ⟨hl,hr,hf,_⟩ := (show Bounds a b same i.val ⟨l,r,f⟩ from valid)
    change l.val ≤ i.val at hl
    change r.val ≤ i.val at hr
    change f.val ≤ i.val at hf
    obtain ⟨ll, el, vl⟩ := increment l x (by omega)
    obtain ⟨rr, er, vr⟩ := increment r y (by omega)
    obtain ⟨ff, ef, vf⟩ := increment f v.faulty (by omega)
    obtain ⟨j, ej, vj⟩ := result_of (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change j.val = i.val + 1 at vj
    have hnext : Bounds a b same j.val ⟨ll,rr,ff⟩ := by
      rw [vj]
      exact increment_bounds a b same i.val _ _ valid x y v.faulty hx hy hd vl vr vf
    have further := tally_spec voters a b same notarize fit ll rr ff j (by omega) hnext
    cases notarize <;> simp_all [shares, lift]
  next guard =>
    have h : i.val = voters.length := by change ¬i.val < voters.length at guard; omega
    exact ⟨l,r,f,rfl,h ▸ valid⟩
termination_by voters.length - i.val
decreasing_by all_goals simp only [Slice.length] at * <;> scalar_tac

private theorem cert_spec (n : U32) (voters : Slice Voter) (a b : Demand) (same notarize : Bool) :
    ∃ x y, certificates n voters a b same notarize = .ok (x,y) ∧ Admitted a b same x y := by
  unfold certificates
  split
  · exact ⟨false,false,rfl, by simp [Admitted]⟩
  rename_i nz
  by_cases fit : voters.length = n.val
  case neg => simp [lift, fit, Admitted]
  obtain ⟨l,r,f,et,ht⟩ := tally_spec voters a b same notarize (by scalar_tac)
    0#u64 0#u64 0#u64 0#usize (by simp) (by simp [Bounds])
  obtain ⟨faults,q,ef,eq,hf,hq⟩ := CommonwareSimplex.CertificateProof.threshold_spec n (by scalar_tac)
  obtain ⟨_,_,_,hl,hr,hd⟩ := ht
  simp only at hl hr hd
  simp [tally, lift, fit, et, ef, eq, Admitted]
  split_ifs <;> simp_all <;> by_cases ma : Missing a <;> by_cases mb : Missing b <;> by_cases lk : Locked a.vote b.vote <;> cases same <;> simp_all <;> omega

private theorem span_total (parent view head cursor : U64) :
    ∃ o, parent_span.first_uncovered_loop admit.closure.Insts.CoreOpsFunctionFnMutTupleU64OptionU64
      parent view head cursor = .ok o := by
  rw [parent_span.first_uncovered_loop]
  unfold parent_span.skips_view parent_span.parent_precedes
  simp [admit.closure.Insts.CoreOpsFunctionFnMutTupleU64OptionU64.call_mut, lift]
  by_cases p : parent.val < cursor.val <;> by_cases v : cursor.val < view.val <;>
    by_cases h : head.val < cursor.val <;> by_cases n : cursor.val < (core.num.U64.saturating_add cursor 1#u64).val <;>
    simp [p,v,h,n] <;> apply span_total
termination_by U64.max - cursor.val
decreasing_by have := (core.num.U64.saturating_add cursor 1#u64).bv.isLt; scalar_tac

private theorem admit_spec (h : Head) (v : U64) (p : Build) :
    ∃ x, admit h v p = .ok x ∧ (x = true → h.linked = true ∧ p.header.parent = h.view) := by
  obtain ⟨o, eo⟩ := span_total p.header.parent v h.view (core.num.U64.saturating_add p.header.parent 1#u64)
  have rev : (h.view = p.header.parent) ↔ (p.header.parent = h.view) := eq_comm
  cases c : h.linked <;> cases k : p.local <;> cases o <;>
    by_cases parent : p.header.parent = h.view <;>
    simp [admit, parent_span.parent_precedes, parent_span.first_uncovered, lift, eo, c, k,
      parent_span.ordinary_parent, parent_span.resolved_parent,
      admit.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionU64.call_once,
      admit.closure_2.Insts.CoreOpsFunctionFnOnceTupleOptionU64.call_once,
      parent_span.captured_parent_valid, parent_span.matches_preferred,
      finality.matches_parent_payload, core.option.Option.as_ref,
      CommonwareSimplex.CertificateProof.notarize_verified_fresh, signing.Signing.new,
      parent, rev] <;>
    split_ifs <;> simp_all <;>
    by_cases payload : h.payload = p.captured_payload <;> simp_all <;> scalar_tac

private theorem demand_spec (h : Head) (v : U64) (o : Option Build) :
    ∃ a, notarize_demand h v o = .ok a ∧ a.vote = .Notarize ∧
      (a.ready ≠ none → h.linked = true ∧ ∃ p, o = some p ∧ p.header.parent = h.view) := by
  cases o with
  | none => exact ⟨_,rfl,rfl,by simp⟩
  | some p =>
    obtain ⟨x, e, hx⟩ := admit_spec h v p
    cases x <;> simp_all [notarize_demand]

private theorem decision_spec (o : Option Build) (n : Bool) (t : U64) :
    ∃ a, decision o n t = .ok a ∧
      a.vote = (if o.isSome then .Finalize else .Nullify) ∧ (o.isSome → n = false → Missing a) := by
  cases o <;> cases n <;> simp [decision, Missing]

private theorem advance_spec (h : Head) (v : U64) (o : Option Build) (n d : Bool) (t : U64)
    (r : Option U64) (hs : h.sealed = true → h.linked = true)
    (hd : o.isSome → d = true → n = true) (hn : n = true → r ≠ none)
    (hp : r ≠ none → h.linked = true ∧ ∃ p, o = some p ∧ p.header.parent = h.view) :
    ∃ out, advance h v o n d t r = .ok out ∧ Extends h v o n d out := by
  cases s : h.sealed <;> cases o <;> simp [advance, Extends, s, lift, core.option.Option.is_some] <;>
    (try split_ifs) <;> simp_all <;> grind

private theorem same_spec (l r : Option Build) :
    ∃ same, same_header l r = .ok same ∧
      (same = true → ∃ x y, l = some x ∧ r = some y ∧ x.header.parent = y.header.parent) := by
  cases l <;> cases r <;> simp [same_header] <;> split_ifs <;> simp_all

private theorem preserve (h : History) (u v : U64) (hu : WellFormed h u) (fresh : u.val < v.val)
    (l r : Option Build) (ln rn ld rd same : Bool) (lo ro : Head)
    (hl : Extends h.left v l ln ld lo) (hr : Extends h.right v r rn rd ro)
    (sh : same = true → ∃ x y, l = some x ∧ r = some y ∧ x.header.parent = y.header.parent)
    (notars : ln = true → rn = true → same = true)
    (decs : l.isSome ≠ r.isSome → ld = true → rd = false) :
    WellFormed ⟨lo, ro, h.equal && (h.left.sealed || h.right.sealed || same || (l.isNone && r.isNone))⟩ v := by
  obtain ⟨lv,rv,ls,rs,inv⟩ := hu
  obtain ⟨oldL, prevL, sealedL, kindL, viewL⟩ := hl
  obtain ⟨oldR, prevR, sealedR, kindR, viewR⟩ := hr
  have lv' : h.left.view ≠ v := by intro e; rw [e] at lv; omega
  have rv' : h.right.view ≠ v := by intro e; rw [e] at rv; omega
  refine ⟨?_,?_,sealedL,sealedR,?_⟩
  · rcases viewL with eq | eq <;> rw [eq] <;> omega
  · rcases viewR with eq | eq <;> rw [eq] <;> omega
  intro xl xr compare
  specialize inv (prevL xl) (prevR xr)
  by_cases sl : h.left.sealed
  · simp [sl, inv (Or.inl sl)]
  by_cases sr : h.right.sealed
  · simp [sr, inv (Or.inr (Or.inl sr))]
  specialize kindL (by simpa using sl) xl
  specialize kindR (by simpa using sr) xr
  cases l <;> cases r <;> simp_all <;> grind

private theorem step_spec (n : U32) (h : History) (u v : U64) (row : history.Round)
    (hu : WellFormed h u) (fresh : u.val < v.val) :
    ∃ out, history.step n v h row = .ok out ∧ WellFormed out v := by
  obtain ⟨same, es, sh⟩ := same_spec row.left row.right
  obtain ⟨a, ea, av, ha⟩ := demand_spec h.left v row.left
  obtain ⟨b, eb, bv, hb⟩ := demand_spec h.right v row.right
  let voters := alloc.vec.Vec.deref row.voters
  obtain ⟨ln,rn,en,hn⟩ := cert_spec n voters a b same true
  obtain ⟨c,ec,cv,hc⟩ := decision_spec row.left ln row.left_decided_at
  obtain ⟨d,ed,dv,hd⟩ := decision_spec row.right rn row.right_decided_at
  let sameD := same || (row.left.isNone && row.right.isNone)
  obtain ⟨ld,rd,ef,hf⟩ := cert_spec n voters c d sameD false
  obtain ⟨x,y,k⟩ := hn
  obtain ⟨z,w,j⟩ := hf
  obtain ⟨_,_,ls,rs,_⟩ := (show WellFormed h u from hu)
  obtain ⟨lo, elo, hlo⟩ := advance_spec h.left v row.left ln ld row.left_decided_at a.ready ls
    (by grind) (by unfold Missing at x; grind) ha
  obtain ⟨ro, ero, hro⟩ := advance_spec h.right v row.right rn rd row.right_decided_at b.ready rs
    (by grind) (by unfold Missing at y; grind) hb
  have notars : ln = true → rn = true → same = true := by
    have locked : Locked a.vote b.vote := by simp [av,bv,Locked]
    grind
  have decs : row.left.isSome ≠ row.right.isSome → ld = true → rd = false := by
    intro different
    cases el : row.left <;> cases er : row.right <;> cases same <;>
      simp_all [sameD, Locked]
  have preserved := preserve h u v hu fresh row.left row.right ln rn ld rd same lo ro hlo hro sh notars decs
  refine ⟨_,?_,preserved⟩
  have sameEq : (do
      if same then (Result.ok true) else if core.option.Option.is_none row.left then
        .ok (core.option.Option.is_none row.right) else .ok false) = Result.ok sameD := by
    unfold sameD
    cases same <;> cases row.left <;> cases row.right <;> rfl
  dsimp only [voters] at en ef
  simp only [history.step, es, ea, eb, en, ec, ed, sameEq, ef, elo, ero, bind_ok, bind_tc_ok]
  dsimp only [sameD] at ef
  cases h.equal <;> cases h.left.sealed <;> cases h.right.sealed <;>
    simp [ec,ed,ef,elo,ero,sameD,Bool.or_assoc]

private theorem successful_bind {r : Result α} {f : α → Result β} {b : β}
    (h : (r >>= f) = Result.ok b) : ∃ a, r = Result.ok a ∧ f a = Result.ok b := by
  cases r using Result.cases <;> simp_all

/-- The running equality bit records each pair of headers through the earlier seal. -/
private theorem equal_step (n : U32) (v : U64) (h next : history.History)
    (r : history.Round) (run : history.step n v h r = Result.ok next) (eqn : next.equal = true) :
    h.equal = true ∧ (h.left.sealed = false → h.right.sealed = false →
      ∀ a b, r.left = some a → r.right = some b → a.header.payload = b.header.payload) := by
  unfold history.step at run
  obtain ⟨same, hs, run⟩ := successful_bind run
  obtain ⟨_, _, run⟩ := successful_bind run
  obtain ⟨_, _, run⟩ := successful_bind run
  obtain ⟨⟨_,_⟩, _, run⟩ := successful_bind run
  obtain ⟨_, _, run⟩ := successful_bind run
  obtain ⟨_, _, run⟩ := successful_bind run
  obtain ⟨sd, hd, run⟩ := successful_bind run
  obtain ⟨⟨_,_⟩, _, run⟩ := successful_bind run
  obtain ⟨_, _, run⟩ := successful_bind run
  obtain ⟨_, _, run⟩ := successful_bind run
  cases he : h.equal <;> simp [he] at run
  · cases run; contradiction
  · refine ⟨rfl, ?_⟩
    intro hl hr a b ha hb
    simp [hl, hr] at run
    cases run
    cases same <;> simp_all [history.same_header, core.option.Option.is_none]
    split_ifs at hs <;> simp_all

/-- Every retained pair comes from an unsealed row. Equality through that row
therefore authenticates the two payloads. -/
private theorem select_preserves (n : U32) (v : U64) (h next : history.History)
    (row : history.Round) (atDelivery : Bool) (prior selected : Option (U64 × U64))
    (run : history.step n v h row = Result.ok next)
    (pick : history.select row h atDelivery prior = Result.ok selected)
    (inv : h.equal = true → ∀ a b, prior = some (a,b) → a = b)
    (equal : next.equal = true) : ∀ a b, selected = some (a,b) → a = b := by
  obtain ⟨previous, agreement⟩ := equal_step n v h next row run equal
  intro a b selected_pair
  have existing := inv previous a b
  cases ch : atDelivery <;> cases hl : h.left.sealed <;> cases hr : h.right.sealed <;>
    simp [history.select, ch, hl, hr] at pick <;> grind

private theorem select_total (row : history.Round) (h : history.History)
    (atDelivery : Bool) (prior : Option (U64 × U64)) :
    ∃ selected, history.select row h atDelivery prior = Result.ok selected := by
  cases atDelivery <;> cases hl : h.left.sealed <;> cases hr : h.right.sealed <;>
    cases rl : row.left <;> cases rr : row.right <;>
    simp [history.select, hl, hr, rl, rr]

private theorem evaluate_spec (n : U32) (rows : Slice history.Round) (delivery : Usize)
    (h : History) (v : U64) (i : Usize) (prior : Option (U64 × U64))
    (hu : WellFormed h v)
    (inv : h.equal = true → ∀ a b, prior = some (a,b) → a = b) :
    ∃ o, evaluate_at_loop n rows delivery h v i prior = .ok o ∧
      ∀ x pair, o = some (x,pair) →
        (∃ u, WellFormed x u) ∧
        (x.equal = true → ∀ a b, pair = some (a,b) → a = b) := by
  rw [evaluate_at_loop]
  split
  next guard =>
    obtain ⟨row, er, _⟩ := result_of (Slice.index_usize_spec rows i guard)
    obtain ⟨j,ej,vj⟩ := result_of (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change j.val = i.val + 1 at vj
    have lt : i.val < rows.length := guard
    cases eqn : U64.checked_add v 1#u64 with
    | none =>
      simp [lift, eqn, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    | some next =>
      have fresh : v.val < next.val := by
        have q := U64.checked_add_bv_spec v 1#u64
        rw [eqn] at q
        scalar_tac
      obtain ⟨out, eo, ho⟩ := step_spec n h v next row hu fresh
      obtain ⟨pair, ep⟩ := select_total row h (decide (i = delivery)) prior
      have inv' := select_preserves n next h out row _ prior pair eo ep inv
      simpa [eqn, lift, core.option.Option.Insts.CoreOpsTry_traitTry.branch, er, ep, eo, ej] using
        evaluate_spec n rows delivery out next j pair ho inv'
  next => exact ⟨some (h,prior),rfl,by intro x pair eqn; cases eqn; exact ⟨⟨v,hu⟩, inv⟩⟩
termination_by rows.length - i.val
decreasing_by all_goals simp only [Slice.length] at * <;> scalar_tac

theorem evaluate_at_spec (n : U32) (rows : Slice history.Round)
    (floor payload : U64) (delivery : Usize) :
    ∃ o, evaluate_at n rows floor payload delivery = .ok o ∧
      ∀ x pair, o = some (x,pair) →
        (∃ u, WellFormed x u) ∧
        (x.equal = true → ∀ a b, pair = some (a,b) → a = b) :=
  evaluate_spec n rows delivery _ floor 0#usize none (by simp [WellFormed]) (by simp)

end CommonwareSimplex.CausalAncestry

namespace commonware_verification_simplex.formal.environment.model.history
open CommonwareSimplex.CausalAncestry

theorem evaluate_at_total (n : U32) (rows : Slice Round) (floor payload : U64)
    (delivery : Usize) : ∃ out, evaluate_at n rows floor payload delivery = .ok out := by
  obtain ⟨out, run, _⟩ := evaluate_at_spec n rows floor payload delivery
  exact ⟨out, run⟩

theorem evaluate_at_agreement (n : U32) (rows : Slice Round) (floor payload : U64)
    (delivery : Usize) (h : History) (l r : U64)
    (run : evaluate_at n rows floor payload delivery = .ok (some (h, some (l,r))))
    (sl : h.left.sealed = true) (sr : h.right.sealed = true) : l = r := by
  obtain ⟨out, eqn, hspec⟩ := evaluate_at_spec n rows floor payload delivery
  have same : out = some (h, some (l,r)) := by rw [run] at eqn; exact (Result.ok_injective eqn).symm
  obtain ⟨⟨_, _, _, left, right, eqp⟩, paired⟩ := hspec _ _ same
  exact paired (eqp (left sl) (right sr) (Or.inl sl)) l r rfl

end commonware_verification_simplex.formal.environment.model.history

namespace commonware_verification_simplex.formal.claims.proofs
open CommonwareSimplex.CausalAncestry

theorem causal_rotating_prefix_true : claim% causal_rotating_prefix := by
  rintro ⟨n, rows, floor, payload⟩
  obtain ⟨o, eo, valid⟩ := evaluate_at_spec n rows.deref floor payload core.num.Usize.MAX
  cases o with
  | none =>
    simp [causal_rotating_prefix, history.evaluate, eo, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some p =>
    obtain ⟨h,pair⟩ := p
    obtain ⟨⟨_,_,_,ls,rs,inv⟩, _⟩ := valid h pair rfl
    cases sl : h.left.sealed <;> cases sr : h.right.sealed <;>
      simp_all [causal_rotating_prefix, history.evaluate, core.option.Option.Insts.CoreOpsTry_traitTry.branch]

end commonware_verification_simplex.formal.claims.proofs
