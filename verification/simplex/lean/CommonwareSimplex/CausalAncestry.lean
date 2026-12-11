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

private def SealBoundary (before after : Head) (view : U64) : Prop :=
  (before.sealed = true → after = before) ∧
  (before.sealed = false → after.sealed = true → after.view = view)

private theorem seal_boundary (h : Head) (v : U64) (o : Option Build)
    (n d : Bool) (t : U64) (r : Option U64) (out : Head)
    (run : advance h v o n d t r = .ok out) : SealBoundary h out v := by
  cases s : h.sealed <;> cases o <;>
    simp [advance, SealBoundary, s, lift, core.option.Option.is_some] at * <;>
    (try split_ifs at run) <;> simp_all <;> grind

private theorem step_spec (n : U32) (h : History) (u v : U64) (row : history.Round)
    (hu : WellFormed h u) (fresh : u.val < v.val) :
    ∃ out, history.step n v h row = .ok out ∧ WellFormed out v ∧
      SealBoundary h.left out.left v ∧ SealBoundary h.right out.right v := by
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
  refine ⟨_,?_,preserved,seal_boundary _ _ _ _ _ _ _ _ elo,seal_boundary _ _ _ _ _ _ _ _ ero⟩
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

private def proposal (left : Bool) (r : history.Round) : Option history.Header :=
  (if left then r.left else r.right).map (·.header)

/-- The running equality bit records each pair of headers through the earlier seal. -/
private theorem equal_step (n : U32) (v : U64) (h next : history.History)
    (r : history.Round) (run : history.step n v h r = Result.ok next) (eqn : next.equal = true) :
    h.equal = true ∧ (h.left.sealed = false → h.right.sealed = false →
      proposal true r = proposal false r) := by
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
    intro hl hr
    simp [hl, hr] at run
    cases run
    cases a : r.left <;> cases b : r.right <;>
      cases same <;> simp_all [proposal, history.same_header, core.option.Option.is_none]
    split_ifs at hs <;> simp_all
    apply (show ∀ x y : Header, x.parent = y.parent → x.payload = y.payload → x = y from by
      rintro ⟨p, x⟩ ⟨q, y⟩; simp_all)
    · assumption
    · assumption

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
  by_cases both : atDelivery = true ∧ h.left.sealed = false ∧ h.right.sealed = false
  · obtain ⟨deliver, hl, hr⟩ := both
    have headers := agreement hl hr
    cases l : row.left <;> cases r : row.right <;>
      simp [history.select, deliver, hl, hr, l, r] at pick <;>
      simp [proposal, l, r] at headers
    · exact existing (pick.trans selected_pair)
    · obtain ⟨eqL, eqR⟩ := Prod.mk.inj (Option.some.inj (pick.trans selected_pair))
      exact eqL.symm.trans ((congrArg Header.payload headers).trans eqR)
  · have old : prior = selected := by
      cases ch : atDelivery <;> cases hl : h.left.sealed <;> cases hr : h.right.sealed <;>
        simp_all [history.select]
    exact existing (old.trans selected_pair)

private theorem select_total (row : history.Round) (h : history.History)
    (atDelivery : Bool) (prior : Option (U64 × U64)) :
    ∃ selected, history.select row h atDelivery prior = Result.ok selected := by
  cases atDelivery <;> cases hl : h.left.sealed <;> cases hr : h.right.sealed <;>
    cases rl : row.left <;> cases rr : row.right <;>
    simp [history.select, hl, hr, rl, rr]

private def BeforeSeal (head : Head) (view : Nat) : Prop :=
  head.sealed = false ∨ view ≤ head.view.val

private def Agrees (rows : Slice history.Round) (floor i : Nat) (h : History) : Prop :=
  h.equal = true →
  ∀ j : Nat, (bound : j < rows.length) → j < i →
    BeforeSeal h.left (floor + j + 1) → BeforeSeal h.right (floor + j + 1) →
    proposal true rows.val[j] = proposal false rows.val[j]

private theorem before_previous (before after : Head) (v : U64) (j : Nat)
    (bound : SealBoundary before after v) (h : BeforeSeal after j) : BeforeSeal before j := by
  cases s : before.sealed with
  | false => exact Or.inl s
  | true => simpa only [bound.1 s] using h

private theorem before_current (before after : Head) (v : U64) (u : U64)
    (bound : SealBoundary before after v) (h : BeforeSeal after v.val)
    (old : before.view.val ≤ u.val) (fresh : u.val < v.val) : before.sealed = false := by
  cases s : before.sealed with
  | false => rfl
  | true =>
    rw [bound.1 s] at h
    rcases h with h | h
    · simp_all
    · omega

private theorem evaluate_spec (n : U32) (rows : Slice history.Round) (delivery : Usize)
    (h : History) (v : U64) (i : Usize) (prior : Option (U64 × U64)) (floor : Nat)
    (position : v.val = floor + i.val) (hu : WellFormed h v) (trace : Agrees rows floor i.val h)
    (inv : h.equal = true → ∀ a b, prior = some (a,b) → a = b) :
    ∃ o, evaluate_at_loop n rows delivery h v i prior = .ok o ∧
      ∀ x pair, o = some (x,pair) →
        (∃ u, WellFormed x u) ∧
        (x.equal = true → ∀ a b, pair = some (a,b) → a = b) ∧ Agrees rows floor rows.length x := by
  rw [evaluate_at_loop]
  split
  next guard =>
    obtain ⟨row, er, ev⟩ := result_of (Slice.index_usize_spec rows i guard)
    obtain ⟨j,ej,vj⟩ := result_of (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change j.val = i.val + 1 at vj
    have lt : i.val < rows.length := guard
    cases eqn : U64.checked_add v 1#u64 with
    | none =>
      simp [lift, eqn, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    | some next =>
      have tick : next.val = v.val + 1 := by
        have q := U64.checked_add_bv_spec v 1#u64
        rw [eqn] at q
        scalar_tac
      have fresh : v.val < next.val := by omega
      obtain ⟨out, eo, ho, lb, rb⟩ := step_spec n h v next row hu fresh
      have traced : Agrees rows floor j.val out := by
        intro eqn k valid earlier lb' rb'
        obtain ⟨old, agrees⟩ := equal_step n next h out row eo eqn
        by_cases prev : k < i.val
        · exact trace old k valid prev (before_previous _ _ _ _ lb lb')
            (before_previous _ _ _ _ rb rb')
        · have atCurrent : k = i.val := by omega
          have view : floor + k + 1 = next.val := by omega
          rw [view] at lb' rb'
          obtain ⟨l, r, _⟩ := hu
          have rowEq : rows.val[k] = row := by subst k; exact ev.symm
          rw [rowEq]
          exact agrees (before_current _ _ _ _ lb lb' l fresh)
            (before_current _ _ _ _ rb rb' r fresh)
      obtain ⟨pair, ep⟩ := select_total row h (decide (i = delivery)) prior
      have inv' := select_preserves n next h out row _ prior pair eo ep inv
      simpa [eqn, lift, core.option.Option.Insts.CoreOpsTry_traitTry.branch, er, ep, eo, ej] using
        evaluate_spec n rows delivery out next j pair floor (by omega) ho traced inv'
  next stop =>
    change ¬ i.val < rows.length at stop
    exact ⟨some (h,prior), rfl, by
      intro x pair eqn
      cases eqn
      exact ⟨⟨v,hu⟩, inv, fun eq k bound prev => trace eq k bound (by omega)⟩⟩
termination_by rows.length - i.val
decreasing_by all_goals simp only [Slice.length] at * <;> scalar_tac

theorem evaluate_at_spec (n : U32) (rows : Slice history.Round)
    (floor payload : U64) (delivery : Usize) :
    ∃ o, evaluate_at n rows floor payload delivery = .ok o ∧
      ∀ x pair, o = some (x,pair) →
        (∃ u, WellFormed x u) ∧
        (x.equal = true → ∀ a b, pair = some (a,b) → a = b) ∧ Agrees rows floor.val rows.length x :=
  evaluate_spec n rows delivery _ floor 0#usize none floor.val (by simp) (by simp [WellFormed])
    (by simp [Agrees]) (by simp)

private def outputHeader (output : Output) : Nat × Header :=
  (output.view.val, ⟨output.parent, output.payload⟩)

private theorem outputHeader_injective : Function.Injective outputHeader := by
  intro a b eqn
  cases a
  cases b
  simp [outputHeader] at eqn
  obtain ⟨h, rfl, rfl⟩ := eqn
  congr
  scalar_tac

/-- Each unskipped row contributes one block, in increasing view order. -/
private def linearize (left : Bool) (view : Nat) : List history.Round → List (Nat × Header)
  | [] => []
  | row :: rest =>
    let tail := linearize left (view + 1) rest
    match proposal left row with
    | none => tail
    | some header => (view + 1, header) :: tail

private theorem linearize_prefix (left : Bool) (view : Nat) {xs ys : List history.Round}
    (h : xs <+: ys) : linearize left view xs <+: linearize left view ys := by
  obtain ⟨tail, rfl⟩ := h
  induction xs generalizing view with
  | nil => simp [linearize]
  | cons row rest ih =>
    simp only [List.cons_append, linearize]
    cases p : proposal left row
    · exact ih (view + 1)
    · simpa only [List.cons_prefix_cons, true_and] using ih (view + 1)

private theorem linearize_agree (rows : List history.Round) (view : Nat)
    (h : ∀ j : Nat, (bound : j < rows.length) →
      proposal true rows[j] = proposal false rows[j]) :
    linearize true view rows = linearize false view rows := by
  induction rows generalizing view with
  | nil => rfl
  | cons row rest ih =>
    have head := h 0 (by simp)
    have tail := ih (view + 1) fun j bound => h (j + 1) (by simpa using bound)
    simp only [linearize, List.getElem_cons_zero] at head ⊢
    rw [head, tail]

private theorem prefix_overlap {A B C D : List α}
    (hab : A <+: B) (hcd : C <+: D) (hbd : B <+: D ∨ D <+: B)
    (i : Nat) (l : i < A.length) (r : i < C.length) : A[i] = C[i] := by
  rcases hbd with hbd | hbd
  · have fl := List.prefix_iff_getElem.mp (hab.trans hbd)
    have fr := List.prefix_iff_getElem.mp hcd
    exact (fl.2 i l).trans (fr.2 i r).symm
  · have fl := List.prefix_iff_getElem.mp hab
    have fr := List.prefix_iff_getElem.mp (hcd.trans hbd)
    exact (fl.2 i l).trans (fr.2 i r).symm

private theorem sealed_lineages (rows : Slice history.Round) (floor : Nat) (h : History)
    (trace : Agrees rows floor rows.length h) (eqn : h.equal = true) :
    let left := linearize true floor (rows.val.take (h.left.view.val - floor))
    let right := linearize false floor (rows.val.take (h.right.view.val - floor))
    left <+: right ∨ right <+: left := by
  intro left right
  let l := h.left.view.val - floor
  let r := h.right.view.val - floor
  have agreesBefore (n : Nat) (hl : n ≤ l) (hr : n ≤ r) :
      linearize true floor (rows.val.take n) = linearize false floor (rows.val.take n) := by
    apply linearize_agree
    intro j bound
    simp only [List.length_take] at bound
    have rowBound : j < rows.length := by simpa [Slice.length] using (show j < rows.val.length by omega)
    have header := trace eqn j rowBound rowBound (Or.inr (by dsimp [l] at hl; omega))
      (Or.inr (by dsimp [r] at hr; omega))
    simpa using header
  by_cases lh : l ≤ r
  · left
    dsimp [left, right]
    rw [agreesBefore l (by rfl) lh]
    apply linearize_prefix
    simpa [List.take_take, Nat.min_eq_left lh] using List.take_prefix l (rows.val.take r)
  · right
    dsimp [left, right]
    rw [← agreesBefore r (by omega) (by rfl)]
    apply linearize_prefix
    have hr : r ≤ l := by omega
    simpa [List.take_take, Nat.min_eq_left hr] using List.take_prefix r (rows.val.take l)

private def prepend (v : Nat) (node : Option Header) (tail : List (Nat × Header)) :=
  match node with
  | none => tail
  | some header => (v, header) :: tail

private def readEntry (view : U64) (node : Option Build) (log : Slice Output) (j : Usize) :
    Result (Usize × Bool) := do
  match node with
  | none => .ok (j, true)
  | some node =>
    if j < Slice.len log then
      let output ← Slice.index_usize log j
      let valid ← if output.view = view then
        if output.parent = node.header.parent then .ok (decide (output.payload = node.header.payload))
        else .ok false
      else .ok false
      let next ← j + 1#usize
      .ok (next, valid)
    else .ok (j, true)

private theorem read_entry_spec (view : U64) (node : Option Build) (log : Slice Output) (j : Usize) :
    ∃ k good, readEntry view node log j = .ok (k, good) ∧
      ∀ tail, good = true → ((log.val.drop k.val).map outputHeader <+: tail) →
        (log.val.drop j.val).map outputHeader <+: prepend view.val (node.map (·.header)) tail := by
  cases node with
  | none => exact ⟨j, true, rfl, by simp [prepend]⟩
  | some node =>
    by_cases fit : j.val < log.length
    · obtain ⟨output, eo, vo⟩ := result_of (Slice.index_usize_spec log j fit)
      obtain ⟨k, ek, vk⟩ := result_of (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      let good := decide (output.view = view ∧ output.parent = node.header.parent ∧
        output.payload = node.header.payload)
      refine ⟨k, good, ?_, ?_⟩
      · have fit' : j < Slice.len log := by scalar_tac
        simp only [readEntry, fit', if_pos, eo, bind_ok, ek]
        dsimp [good]
        split_ifs <;> simp_all
      · intro tail eqn pref
        have all : output.view = view ∧ output.parent = node.header.parent ∧
            output.payload = node.header.payload := by simpa [good] using eqn
        have hdr : outputHeader output = (view.val, node.header) := by
          rcases all with ⟨hv, hp, hd⟩
          cases ch : node.header
          simp_all [outputHeader]
        change k.val = j.val + 1 at vk
        rw [List.drop_eq_getElem_cons fit, ← vo, List.map_cons, hdr]
        simpa [prepend, vk] using pref
    · have empty : log.val.drop j.val = [] := List.drop_eq_nil_of_le (by simpa [Slice.length] using fit)
      have fit' : ¬ j < Slice.len log := by scalar_tac
      exact ⟨j, true, by simp [readEntry, fit'], by simp [empty]⟩

private theorem bind_loop_spec (rows : Slice history.Round) (view tip : U64) (left : Bool)
    (log : Slice Output) (deadline : U64) (i j : Usize) (valid : Bool) :
    ∃ v k good, binds_loop rows view tip left log deadline i j valid = .ok (v, k, good) ∧
      (good = true → valid = true) ∧
      (good = true → v = tip → k.val = log.length →
        (log.val.drop j.val).map outputHeader <+:
          linearize left view.val ((rows.val.drop i.val).take (tip.val - view.val))) := by
  rw [binds_loop]
  by_cases hv : valid = true
  · by_cases hi : i.val < rows.length
    · by_cases ht : view.val < tip.val
      · obtain ⟨vv, ev, tv⟩ := result_of (U64.add_spec (x := view) (y := 1#u64) (by scalar_tac))
        change vv.val = view.val + 1 at tv
        obtain ⟨ii, ei, ti⟩ := result_of (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        change ii.val = i.val + 1 at ti
        obtain ⟨row, er, tr⟩ := result_of (Slice.index_usize_spec rows i hi)
        let node := if left then row.left else row.right
        let clock := if left then row.left_decided_at else row.right_decided_at
        obtain ⟨jj, passed, read, takeEntry⟩ := read_entry_spec vv node log j
        let timely := if vv = tip ∧ deadline.val < clock.val then false else passed
        obtain ⟨v,k,good,run,valid',h⟩ :=
          bind_loop_spec rows vv tip left log deadline ii jj timely
        refine ⟨v,k,good,?_,by simp [hv],?_⟩
        · have side :
              (if left then .ok (row.left,row.left_decided_at) else .ok (row.right,row.right_decided_at)) =
                Result.ok (node,clock) := by cases left <;> rfl
          have hi' : i < Slice.len rows := by scalar_tac
          have ht' : view < tip := by scalar_tac
          simp only [hv, ite_true, if_pos hi', if_pos ht', ev, er, bind_ok, side]
          change (readEntry vv node log j >>= fun (j', b) =>
            (if vv = tip then if deadline < clock then .ok false else .ok b else .ok b) >>= fun admissible =>
            (i + 1#usize) >>= fun next =>
            binds_loop rows vv tip left log deadline next j' admissible) = .ok (v,k,good)
          rw [read]
          by_cases eqView : vv = tip <;> by_cases late : deadline.val < clock.val <;>
            simpa [ei, timely, eqView, late] using run
        · intro ok done consumed
          have passed' : passed = true := by
            have accepted := valid' ok
            by_cases late : vv = tip ∧ deadline.val < clock.val <;> simp_all [timely]
          have proof := takeEntry _ passed' (h ok done consumed)
          have split : (rows.val.drop i.val).take (tip.val - view.val) =
              row :: (rows.val.drop ii.val).take (tip.val - vv.val) := by
            rw [List.drop_eq_getElem_cons hi, ← tr, ti]
            have diff : tip.val - view.val = (tip.val - vv.val) + 1 := by omega
            rw [diff]
            rfl
          rw [split]
          simpa [linearize, prepend, proposal, node, ← tv] using proof
      · refine ⟨view,j,true,?_,by simp [hv],?_⟩
        · simp [hv, Slice.len_val, hi, ht]
        · intro _ _ consumed
          have empty : log.val.drop j.val = [] := List.drop_eq_nil_of_le (by simpa [Slice.length] using consumed.ge)
          simp [empty]
    · refine ⟨view,j,true,?_,by simp [hv],?_⟩
      · simp [hv, Slice.len_val, hi]
      · intro _ _ consumed
        have empty : log.val.drop j.val = [] := List.drop_eq_nil_of_le (by simpa [Slice.length] using consumed.ge)
        simp [empty]
  · have invalid : valid = false := Bool.eq_false_of_not_eq_true hv
    exact ⟨view,j,false,by simp [invalid],by simp,by simp⟩
termination_by rows.length - i.val
decreasing_by all_goals simp only [Slice.length] at * <;> scalar_tac

private theorem observes_spec (rows : Slice history.Round) (floor : U64) (head : Head)
    (left : Bool) (obs : Observation) :
    ∃ b, observes rows floor head left obs = .ok b ∧
      (b = true → obs.entries.val = [] ∨ head.sealed = true ∧
        obs.entries.val.map outputHeader <+:
          linearize left floor.val (rows.val.take (head.view.val - floor.val))) := by
  let log := alloc.vec.Vec.deref obs.entries
  have logEq : obs.entries.deref = log := rfl
  have entries : log.val = obs.entries.val := by
    simp [log, alloc.vec.Vec.deref, Slice.from_val]
  by_cases empty : log.val = []
  · exact ⟨true, by simp [observes, logEq, core.slice.Slice.is_empty, Slice.length, empty],
      fun _ => Or.inl (entries.symm.trans empty)⟩
  cases sealed : head.sealed
  · exact ⟨false, by simp [observes, logEq, core.slice.Slice.is_empty, Slice.length, empty, sealed],
      by simp⟩
  · obtain ⟨v, k, good, run, _, spec⟩ :=
      bind_loop_spec rows floor head.view left log obs.at 0#usize 0#usize true
    refine ⟨good && decide (v = head.view ∧ k = Slice.len log), ?_, ?_⟩
    · cases good <;> by_cases endView : v = head.view <;>
        simp [observes, logEq, core.slice.Slice.is_empty, Slice.length, empty, sealed, binds, run, endView]
    · intro hb
      have check := Bool.and_eq_true_iff.mp hb
      have endView : v = head.view ∧ k = Slice.len log := of_decide_eq_true check.2
      have consumed : k.val = log.length := by rw [endView.2, Slice.len_val]
      exact Or.inr ⟨rfl, by simpa [entries] using spec check.1 endView.1 consumed⟩

private theorem admitted_overlap (rows : Slice history.Round) (floor : U64) (h : History)
    (left right : Observation)
    (valid : ∃ u, WellFormed h u) (trace : Agrees rows floor.val rows.length h)
    (hl : left.entries.val = [] ∨ h.left.sealed = true ∧ left.entries.val.map outputHeader <+:
      linearize true floor.val (rows.val.take (h.left.view.val - floor.val)))
    (hr : right.entries.val = [] ∨ h.right.sealed = true ∧ right.entries.val.map outputHeader <+:
      linearize false floor.val (rows.val.take (h.right.view.val - floor.val))) :
    ∀ i : Nat, (l : i < left.entries.val.length) → (r : i < right.entries.val.length) →
      left.entries.val[i] = right.entries.val[i] := by
  intro i ll rr
  rcases hl with empty | ⟨sl, pl⟩
  · exfalso
    rw [empty] at ll
    simp at ll
  rcases hr with empty | ⟨sr, pr⟩
  · exfalso
    rw [empty] at rr
    simp at rr
  obtain ⟨_,_,_,linkedL,linkedR,equal⟩ := valid
  have eq := equal (linkedL sl) (linkedR sr) (Or.inl sl)
  have compare := sealed_lineages rows floor.val h trace eq
  apply outputHeader_injective
  have matchAt := prefix_overlap pl pr compare i (by simpa using ll) (by simpa using rr)
  rw [List.getElem_map, List.getElem_map] at matchAt
  exact matchAt

private theorem evaluate_trace (n : U32) (rows : Slice history.Round) (floor payload : U64) :
    ∃ o, evaluate n rows floor payload = .ok o ∧
      ∀ h, o = some h → (∃ u, WellFormed h u) ∧ Agrees rows floor.val rows.length h := by
  obtain ⟨o, run, spec⟩ := evaluate_at_spec n rows floor payload core.num.Usize.MAX
  cases o with
  | none =>
    refine ⟨none, ?_, by simp⟩
    simp [evaluate, run, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some p =>
    obtain ⟨h,pair⟩ := p
    obtain ⟨wf, _, trace⟩ := spec h pair rfl
    refine ⟨some h, ?_, by intro x eqn; cases eqn; exact ⟨wf,trace⟩⟩
    simp [evaluate, run, core.option.Option.Insts.CoreOpsTry_traitTry.branch]

theorem outputs_spec (n : U32) (rows : Slice history.Round) (floor payload : U64)
    (left right : Observation) :
    ∃ b, outputs_admitted n rows floor payload left right = .ok b ∧
      (b = true → ∀ i : Nat, (l : i < left.entries.val.length) → (r : i < right.entries.val.length) →
        left.entries.val[i] = right.entries.val[i]) := by
  obtain ⟨o, run, spec⟩ := evaluate_trace n rows floor payload
  cases o with
  | none => exact ⟨false, by simp [outputs_admitted, run], by simp⟩
  | some h =>
    obtain ⟨wf, trace⟩ := spec h rfl
    obtain ⟨l, el, hl⟩ := observes_spec rows floor h.left true left
    obtain ⟨r, er, hr⟩ := observes_spec rows floor h.right false right
    refine ⟨l && r, ?_, ?_⟩
    · cases l <;> simp [outputs_admitted, run, el, er]
    · intro ok
      obtain ⟨bl, br⟩ := Bool.and_eq_true_iff.mp ok
      exact admitted_overlap rows floor h left right wf trace (hl bl) (hr br)

private theorem output_prefix_spec (left right : Slice Output) (i : Usize)
    (agree : ∀ k : Nat, (l : k < left.length) → (r : k < right.length) →
      left.val[k] = right.val[k]) : output.prefix_loop left right i true = .ok true := by
  rw [output.prefix_loop]
  by_cases hl : i.val < left.length
  · by_cases hr : i.val < right.length
    · obtain ⟨l,el,vl⟩ := result_of (Slice.index_usize_spec left i hl)
      obtain ⟨r,er,vr⟩ := result_of (Slice.index_usize_spec right i hr)
      obtain ⟨j,ej,vj⟩ := result_of (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have equal : l = r := by rw [vl,vr]; exact agree i.val hl hr
      rw [← equal] at er
      simpa [Slice.len_val, hl,hr,el,er,ej] using output_prefix_spec left right j agree
    · simp [Slice.len_val,hl,hr]
  · simp [Slice.len_val,hl]
termination_by left.length - i.val
decreasing_by all_goals simp only [Slice.length] at * <;> scalar_tac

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
  obtain ⟨⟨_, _, _, left, right, eqp⟩, paired, _⟩ := hspec _ _ same
  exact paired (eqp (left sl) (right sr) (Or.inl sl)) l r rfl

theorem outputs_admitted_total (n : U32) (rows : Slice Round) (floor payload : U64)
    (left right : Observation) :
    ∃ b, outputs_admitted n rows floor payload left right = .ok b := by
  obtain ⟨b, run, _⟩ := outputs_spec n rows floor payload left right
  exact ⟨b, run⟩

theorem outputs_admitted_agreement (n : U32) (rows : Slice Round) (floor payload : U64)
    (left right : Observation) (run : outputs_admitted n rows floor payload left right = .ok true)
    (i : Nat) (l : i < left.entries.val.length) (r : i < right.entries.val.length) :
    left.entries.val[i] = right.entries.val[i] := by
  obtain ⟨b, check, spec⟩ := outputs_spec n rows floor payload left right
  exact spec (Result.ok_injective (check.symm.trans run)) i l r

/-- Either admitted observation may have published the shorter prefix. -/
theorem outputs_admitted_prefix (n : U32) (rows : Slice Round) (floor payload : U64)
    (left right : Observation) (run : outputs_admitted n rows floor payload left right = .ok true) :
    left.entries.val <+: right.entries.val ∨ right.entries.val <+: left.entries.val := by
  by_cases le : left.entries.val.length ≤ right.entries.val.length
  · left
    exact List.prefix_iff_getElem.mpr ⟨le, fun i l =>
      outputs_admitted_agreement n rows floor payload left right run i l (by omega)⟩
  · right
    exact List.prefix_iff_getElem.mpr ⟨by omega, fun i r =>
      (outputs_admitted_agreement n rows floor payload left right run i (by omega) r).symm⟩

/-- A common deterministic per-payload projection preserves the observed prefix relation. -/
theorem outputs_admitted_projected_prefix (n : U32) (rows : Slice Round) (floor payload : U64)
    (left right : Observation) (run : outputs_admitted n rows floor payload left right = .ok true)
    (project : U64 → List α) :
    left.entries.val.flatMap (fun o => project o.payload) <+:
        right.entries.val.flatMap (fun o => project o.payload) ∨
      right.entries.val.flatMap (fun o => project o.payload) <+:
        left.entries.val.flatMap (fun o => project o.payload) := by
  have preserves (l r : List Output) (h : l <+: r) :
      l.flatMap (fun o => project o.payload) <+: r.flatMap (fun o => project o.payload) := by
    obtain ⟨tail, rfl⟩ := h
    exact ⟨tail.flatMap (fun o => project o.payload), by rw [List.flatMap_append]⟩
  exact (outputs_admitted_prefix n rows floor payload left right run).imp
    (preserves _ _) (preserves _ _)

end commonware_verification_simplex.formal.environment.model.history

namespace commonware_verification_simplex.formal.claims.proofs
open CommonwareSimplex.CausalAncestry

theorem causal_rotating_prefix_true : claim% causal_rotating_prefix := by
  rintro ⟨n, rows, floor, payload, left, right⟩
  obtain ⟨o, run, spec⟩ := evaluate_trace n rows.deref floor payload
  cases o with
  | none => simp [causal_rotating_prefix, run]
  | some h =>
    obtain ⟨wf, trace⟩ := spec h rfl
    have wf' := wf
    obtain ⟨_,_,_,ls,rs,inv⟩ := wf'
    obtain ⟨l,el,hl⟩ := observes_spec rows.deref floor h.left true left
    obtain ⟨r,er,hr⟩ := observes_spec rows.deref floor h.right false right
    have agree (bl : l = true) (br : r = true) :
        output.prefix left.entries.deref right.entries.deref = .ok true := by
      apply output_prefix_spec
      simpa [Slice.length, alloc.vec.Vec.deref, Slice.from_val] using
        admitted_overlap _ _ _ _ _ wf trace (hl bl) (hr br)
    cases sl : h.left.sealed <;> cases sr : h.right.sealed <;> cases l <;> cases r <;>
      simp_all [causal_rotating_prefix]

end commonware_verification_simplex.formal.claims.proofs
