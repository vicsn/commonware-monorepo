module
public import CommonwareSake.Steps

/-! # What the steps compute on the hashed instance

What the four production steps of `cryptography/src/handshake/sake/rules.rs` compute on the
hashed instance of `cryptography/src/handshake/sake/formal/environment/model/instance.rs`, for every hash whose
functions return, and what the claims' collision checks compute. The steps commit the same terms
as on the symbolic instance; only their comparisons differ, which read the bytes of digests.
Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std Result CommonwareVerification
open formal.environment.model.symbolic formal.environment.model.instance formal.environment.harness formal.environment.extract
@[expose] public section

variable {H D : Type _} {HI : formal_hash.Hash H Term D}
  {A : core.convert.AsRef D (Slice Std.U8)} {h : H}

/-- A hash whose functions return: the hypotheses that `#check_claims` grants a claim. -/
structure Lawful (HI : formal_hash.Hash H Term D) (A : core.convert.AsRef D (Slice Std.U8))
    (h : H) : Prop where
  /-- `hash` returns. -/
  hash_ok : ∀ t, ∃ d, HI.hash h t = ok d
  /-- `as_ref` returns. -/
  as_ref_ok : ∀ d, ∃ s, A.as_ref d = ok s

/-- The hypotheses that `#check_claims` grants a claim over a hash make it lawful. -/
theorem Lawful.of (hash_ok : ∀ (self : H) t, ∃ d, HI.hash self t = ok d)
    (as_ref_ok : ∀ d, ∃ s, A.as_ref d = ok s) : Lawful HI A h :=
  ⟨hash_ok h, as_ref_ok⟩

/-- The digest of a term. -/
noncomputable def digestF (law : Lawful HI A h) (t : Term) : D := Classical.choose (law.hash_ok t)

/-- The bytes of a digest. -/
noncomputable def bytesF (law : Lawful HI A h) (d : D) : Slice Std.U8 :=
  Classical.choose (law.as_ref_ok d)

/-- The bytes of the digest of a term. -/
noncomputable def viewF (law : Lawful HI A h) (t : Term) : Slice Std.U8 :=
  bytesF law (digestF law t)

@[simp] theorem hash_eq (law : Lawful HI A h) (t : Term) : HI.hash h t = ok (digestF law t) :=
  Classical.choose_spec (law.hash_ok t)

@[simp] theorem view_fold (law : Lawful HI A h) (t : Term) :
    bytesF law (digestF law t) = viewF law t := rfl

@[simp] theorem as_ref_eq (law : Lawful HI A h) (d : D) : A.as_ref d = ok (bytesF law d) :=
  Classical.choose_spec (law.as_ref_ok d)

/-! ## Comparing bytes -/

theorem spec_exists {α : Type _} {m : Result α} {P : α → Prop} (hm : m ⦃ x => P x ⦄) :
    ∃ x, m = ok x ∧ P x := by
  cases m <;> simp_all

/-- `bytes_eq_loop` from index `i` decides equality, given equal lengths and equal prefixes. -/
theorem bytes_eq_loop.spec (a b : Slice Std.U8) (i : Std.Usize) (len : a.length = b.length)
    (le : i.val ≤ a.length) (prefix_eq : a.val.take i.val = b.val.take i.val) :
    formal_hash.bytes_eq_loop a b i ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold formal_hash.bytes_eq_loop
  step*
  · have same : i2 = i3 := UScalar.eq_of_val_eq (by simpa using ‹¬(i2 != i3) = true›)
    have lt : i.val < a.val.length := by scalar_tac
    have ltb : i.val < b.val.length := by scalar_tac
    rw [i4_post, List.take_add_one, List.take_add_one, prefix_eq]
    simp [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem ltb, ← i2_post, ← i3_post,
      same]
  · have done : a.length ≤ i.val := by scalar_tac
    have done' : b.val.length ≤ i.val := by scalar_tac
    rw [List.take_of_length_le done, List.take_of_length_le done'] at prefix_eq
    simp only [true_iff]
    exact Slice.ext a b prefix_eq
termination_by a.length - i.val
decreasing_by scalar_decr_tac

/-- `bytes_eq` decides equality. -/
theorem bytes_eq.spec (a b : Slice Std.U8) :
    formal_hash.bytes_eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold formal_hash.bytes_eq
  simp only []
  split
  · rename_i differ
    simp only [Std.WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro rfl
    simp at differ
  · rename_i same
    exact bytes_eq_loop.spec a b 0#usize (by have := UScalar.eq_of_val_eq (by simpa using same : a.len.val = b.len.val); simpa using congrArg UScalar.val this) (by simp) (by simp)

theorem bytes_eq_ok (a b : Slice Std.U8) : formal_hash.bytes_eq a b = ok (decide (a = b)) := by
  obtain ⟨r, hr, hp⟩ := spec_exists (bytes_eq.spec a b)
  rw [hr]; cases r <;> by_cases e : a = b <;> simp_all

@[simp] theorem same_eq (law : Lawful HI A h) (a b : D) :
    formal_hash.same A a b = ok (decide (bytesF law a = bytesF law b)) := by
  simp [formal_hash.same, as_ref_eq law, bytes_eq_ok]

/-! ## The instance -/

/-- The hashed instance, and the identity of a peer under it. -/
abbrev HT (HI : formal_hash.Hash H Term D) (A : core.convert.AsRef D (Slice Std.U8)) :=
  Hashed.Insts.Commonware_verification_sakeRulesTermsTermClause0_DigestTermUsize HI A

abbrev HP (HI : formal_hash.Hash H Term D) (A : core.convert.AsRef D (Slice Std.U8)) :=
  Keyed.Insts.Commonware_verification_sakeRulesPeerTermTerm HI A

/-- Whether `signature` signs, for the identity `peer`, a term whose digest has the bytes of the
digest of `transcript`. -/
noncomputable def hverifies (law : Lawful HI A h) (peer transcript signature : Term) : Bool :=
  match peer, signature with
  | .Identity key, .Signature key' message =>
    decide (key = key' ∧ viewF law message = viewF law transcript)
  | _, _ => false

section
open Hashed.Insts.Commonware_verification_sakeRulesTermsTermClause0_DigestTermUsize

@[simp] theorem htime_ok (s : Hashed H) (t : Term) (ms : Std.U64) :
    time HI A s t ms = RustM.ok (.Commit t (.Time ms)) := by
  simp [time]

@[simp] theorem hephemeral_ok (s : Hashed H) (t k : Term) :
    ephemeral HI A s t k = RustM.ok (.Commit t k) := by
  simp [ephemeral]

@[simp] theorem hpublic_ok (s : Hashed H) (n : Std.Usize) :
    «public» HI A s n = RustM.ok (.Ephemeral n 0#u64) := by
  simp [«public»]

@[simp] theorem hexchange_ok (s : Hashed H) (t : Term) (n : Std.Usize) (peer : Term) :
    exchange HI A s t n peer =
      RustM.ok (if lowOrder peer then (false, t) else (true, .Commit t (dh n peer))) := by
  simp [exchange]

@[simp] theorem hconfirmation_l2d (law : Lawful HI A h) (t : Term) :
    confirmation HI A { hash := h } t listenerLabel =
      RustM.ok (digestF law (.Code t listenerTag)) := by
  simp [confirmation, hash_eq law]

@[simp] theorem hconfirmation_d2l (law : Lawful HI A h) (t : Term) :
    confirmation HI A { hash := h } t dialerLabel =
      RustM.ok (digestF law (.Code t dialerTag)) := by
  simp [confirmation, hash_eq law]

@[simp] theorem hsame_ok (law : Lawful HI A h) (s : Hashed H) (a b : D) :
    Hashed.Insts.Commonware_verification_sakeRulesTermsTermClause0_DigestTermUsize.same HI A s a b =
      RustM.ok (decide (bytesF law a = bytesF law b)) := by
  simp [Hashed.Insts.Commonware_verification_sakeRulesTermsTermClause0_DigestTermUsize.same,
    same_eq law]

end

section
open Keyed.Insts.Commonware_verification_sakeRulesPeerTermTerm

@[simp] theorem keyed_commit_ok (s : Keyed H) (t : Term) :
    Keyed.Insts.Commonware_verification_sakeRulesPeerTermTerm.commit HI A s t =
      RustM.ok (.Commit t s.identity) := by
  simp [Keyed.Insts.Commonware_verification_sakeRulesPeerTermTerm.commit]

@[simp] theorem keyed_verify_ok (law : Lawful HI A h) (peer t signature : Term) :
    verify HI A { hash := h, identity := peer } t signature =
      RustM.ok (hverifies law peer t signature) := by
  cases peer <;> cases signature <;>
    simp [verify, hverifies, hash_eq law, same_eq law]
  all_goals congr

end

/-! ## The steps -/

theorem hdial_start_eq (early : Bool) (transcript : Term) (now : Std.U64) (window : rules.Window)
    (dialer : Signer) (listener : Term) (secret : Std.Usize) :
    rules.dial_start (HT HI A)
      Signer.Insts.Commonware_verification_sakeRulesIdentityTermTerm (HP HI A)
      Draw.Insts.Commonware_verification_sakeRulesFreshUsize { hash := h }
      { early, transcript, now, window, signer := dialer,
        peer := { hash := h, identity := listener } } secret =
    RustM.ok (secret, dialKept early transcript now dialer listener secret,
      { time_ms := now, epk := .Ephemeral secret 0#u64,
        sig := .Signature (.Key dialer) (dialSigned early transcript now dialer listener secret) })
    := by
  cases early <;> simp [rules.dial_start, dialKept, dialSigned]

/-- What a listener's first step returns on the hashed instance. -/
noncomputable def hListenStart (law : Lawful HI A h) (early : Bool) (transcript : Term)
    (now : Std.U64) (window : rules.Window) (listener : Signer) (dialer : Term)
    (secret : Std.Usize) (msg : rules.Syn Term Term) :
    core.result.Result (Term × rules.SynAck Term Term D) rules.Rejection :=
  if inside window msg.time_ms then
    if hverifies law dialer (listenOpening early transcript listener dialer msg) msg.sig then
      if lowOrder msg.epk then .Err .Ephemeral
      else
        let agreed := listenSecret early transcript now listener dialer secret msg
        .Ok (agreed,
          { time_ms := now, epk := .Ephemeral secret 0#u64,
            sig := .Signature (.Key listener)
              (listenSigned early transcript now listener dialer secret msg),
            confirmation := digestF law (.Code agreed listenerTag) })
    else .Err .Signature
  else .Err .Timestamp

theorem hlisten_start_eq (law : Lawful HI A h) (early : Bool) (transcript : Term) (now : Std.U64)
    (window : rules.Window) (listener : Signer) (dialer : Term) (secret : Std.Usize)
    (msg : rules.Syn Term Term) :
    rules.listen_start (HT HI A)
      Signer.Insts.Commonware_verification_sakeRulesIdentityTermTerm (HP HI A)
      Draw.Insts.Commonware_verification_sakeRulesFreshUsize { hash := h }
      { early, transcript, now, window, signer := listener,
        peer := { hash := h, identity := dialer } } secret msg =
    RustM.ok (hListenStart law early transcript now window listener dialer secret msg) := by
  simp only [rules.listen_start, contains_ok, hListenStart]
  by_cases hw : inside window msg.time_ms
  · by_cases hl : lowOrder msg.epk <;>
      cases early <;> simp [hw, hl, listenOpening, listenSigned, listenSecret, keyed_verify_ok law,
        hconfirmation_l2d law]
  · simp [hw]

/-- A listener whose secret must not be drawn fails exactly when it would accept. -/
theorem hlisten_start_unavailable (law : Lawful HI A h) (early : Bool) (transcript : Term)
    (now : Std.U64) (window : rules.Window) (listener : Signer) (dialer : Term)
    (msg : rules.Syn Term Term) :
    rules.listen_start (HT HI A)
      Signer.Insts.Commonware_verification_sakeRulesIdentityTermTerm (HP HI A)
      Unavailable.Insts.Commonware_verification_sakeRulesFreshUsize { hash := h }
      { early, transcript, now, window, signer := listener,
        peer := { hash := h, identity := dialer } } () msg =
    if inside window msg.time_ms then
      if hverifies law dialer (listenOpening early transcript listener dialer msg) msg.sig then
        RustM.fail .panic
      else RustM.ok (.Err .Signature)
    else RustM.ok (.Err .Timestamp) := by
  simp only [rules.listen_start, contains_ok]
  by_cases hw : inside window msg.time_ms
  · cases early <;>
      simp [hw, listenOpening, keyed_verify_ok law,
        Unavailable.Insts.Commonware_verification_sakeRulesFreshUsize.draw]
  · simp [hw]

/-- The transcript under which a dialer verifies the listener's signature. -/
def hDialSignedBack {C : Type _} (transcript : Term) (msg : rules.SynAck Term Term C) : Term :=
  Term.Commit (Term.Commit transcript (.Time msg.time_ms)) msg.epk

/-- The secret transcript of a dialer. -/
def hDialSecret {C : Type _} (secret : Std.Usize) (transcript : Term)
    (msg : rules.SynAck Term Term C) : Term :=
  Term.Commit (hDialSignedBack transcript msg) (dh secret msg.epk)

/-- What a dialer's last step returns on the hashed instance. -/
noncomputable def hDialEnd (law : Lawful HI A h) (secret : Std.Usize) (transcript listener : Term)
    (window : rules.Window) (msg : rules.SynAck Term Term D) :
    core.result.Result (D × Term) rules.Rejection :=
  if inside window msg.time_ms then
    if hverifies law listener (hDialSignedBack transcript msg) msg.sig then
      if lowOrder msg.epk then .Err .Ephemeral
      else
        let agreed := hDialSecret secret transcript msg
        if bytesF law msg.confirmation = viewF law (.Code agreed listenerTag) then
          .Ok (digestF law (.Code agreed dialerTag), agreed)
        else .Err .Confirmation
    else .Err .Signature
  else .Err .Timestamp

theorem hdial_end_eq (law : Lawful HI A h) (secret : Std.Usize) (transcript listener : Term)
    (window : rules.Window) (msg : rules.SynAck Term Term D) :
    rules.dial_end (HT HI A) (HP HI A) { hash := h } secret transcript
      { hash := h, identity := listener } window msg =
    RustM.ok (hDialEnd law secret transcript listener window msg) := by
  simp only [rules.dial_end, contains_ok, hDialEnd]
  by_cases hw : inside window msg.time_ms
  · by_cases hl : lowOrder msg.epk <;> simp [hw, hl, hDialSecret, hDialSignedBack, keyed_verify_ok law, hconfirmation_l2d law,
      hconfirmation_d2l law, hsame_ok law]
    split_ifs <;> simp_all
  · simp [hw]

/-- What a listener's last step returns on the hashed instance. -/
noncomputable def hListenEnd (law : Lawful HI A h) (transcript : Term) (confirmation : D) :
    Option Term :=
  if bytesF law confirmation = viewF law (.Code transcript dialerTag) then .some transcript
  else .none

theorem hlisten_end_eq (law : Lawful HI A h) (transcript : Term) (confirmation : D) :
    rules.listen_end (HT HI A) { hash := h } transcript confirmation =
    RustM.ok (hListenEnd law transcript confirmation) := by
  simp only [rules.listen_end, hListenEnd, dialerLabel_eq, hconfirmation_d2l law, hsame_ok law, bind_ok]
  by_cases e : bytesF law confirmation = viewF law (.Code transcript dialerTag) <;> simp [e]

/-! ## The claims' terms -/

theorem is_collision_eq (law : Lawful HI A h) (a b : Term) :
    formal_hash.is_collision Term.Insts.CoreCmpPartialEqTerm HI A h { a, b } =
      RustM.ok (decide (a ≠ b ∧ viewF law a = viewF law b)) := by
  by_cases e : a = b
  · subst e; simp [formal_hash.is_collision]
  · simp [formal_hash.is_collision, formal_hash.collides, e, hash_eq law, same_eq law]
    congr

/-- Whether a verifier cannot tell two signatures apart. -/
noncomputable def alikeB (law : Lawful HI A h) (a b : Term) : Bool :=
  match a, b with
  | .Signature k x, .Signature l y => decide (k = l ∧ viewF law x = viewF law y)
  | _, _ => decide (a = b)

theorem alike_eq (law : Lawful HI A h) (a b : Term) :
    formal.claims.terms.alike HI A h a b = RustM.ok (alikeB law a b) := by
  cases a <;> cases b <;> simp [formal.claims.terms.alike, alikeB, hash_eq law, same_eq law,]
  all_goals congr

@[simp] theorem signed_against_sig (k m t : Term) :
    signed_against (.Signature k m) t = RustM.ok (some { a := m, b := t }) := by
  simp [signed_against]

@[simp] theorem signed_both_sig (k m l n : Term) :
    signed_both (.Signature k m) (.Signature l n) = RustM.ok (some { a := m, b := n }) := by
  simp [signed_both]

@[simp] theorem dial_checks_eq {C : Type _} (t : Term) (msg : rules.SynAck Term Term C) :
    dial_checks t msg.time_ms msg.epk = RustM.ok (hDialSignedBack t msg) := by
  simp [dial_checks, hDialSignedBack]

@[simp] theorem listen_checks_eq (early : Bool) (t : Term) (listener : Signer) (dialer : Term)
    (msg : rules.Syn Term Term) :
    listen_checks early t listener dialer msg =
      RustM.ok (listenOpening early t listener dialer msg) := by
  cases early <;> simp [listen_checks, listenOpening, formal.environment.model.symbolic.identity]

end
end commonware_verification_sake.formal
