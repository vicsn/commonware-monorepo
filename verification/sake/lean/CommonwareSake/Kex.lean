module
public import CommonwareSake.Hashed

/-! # What the steps compute under any key exchange

What the production steps of `cryptography/src/handshake/sake/rules.rs` compute on the hashed
instance when the key exchange is any `Exchange` whose functions return, as the claims about
signatures and versions take it. Nothing is known of the keys and secrets it returns. Checked;
nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std Result CommonwareVerification
open formal.environment.model.symbolic formal.environment.model.instance formal.environment.harness formal.environment.extract
@[expose] public section

variable {H D K : Type _} {HI : formal_hash.Hash H Term D}
  {A : core.convert.AsRef D (Slice Std.U8)} {h : H}
  {KI : rules.Exchange K Term Term Std.Usize} {k : K}

/-- A key exchange whose functions return: the hypotheses that `#check_claims` grants a claim. -/
structure KLawful (KI : rules.Exchange K Term Term Std.Usize) (k : K) : Prop where
  /-- `public` returns. -/
  public_ok : ∀ s, ∃ e, KI.«public» k s = ok e
  /-- `exchange` returns. -/
  exchange_ok : ∀ t s p, ∃ r, KI.exchange k t s p = ok r

/-- The hypotheses that `#check_claims` grants a claim over a key exchange make it lawful. -/
theorem KLawful.of (public_ok : ∀ (self : K) s, ∃ e, KI.«public» self s = ok e)
    (exchange_ok : ∀ (self : K) t s p, ∃ r, KI.exchange self t s p = ok r) : KLawful KI k :=
  ⟨public_ok k, exchange_ok k⟩

/-- The public key of a secret. -/
noncomputable def pubF (kl : KLawful KI k) (s : Std.Usize) : Term :=
  Classical.choose (kl.public_ok s)

/-- Whether an exchange is contributory, and the transcript it leaves. -/
noncomputable def exchF (kl : KLawful KI k) (t : Term) (s : Std.Usize) (p : Term) : Bool × Term :=
  Classical.choose (kl.exchange_ok t s p)

@[simp] theorem kpublic_eq (kl : KLawful KI k) (s : Std.Usize) :
    KI.«public» k s = ok (pubF kl s) :=
  Classical.choose_spec (kl.public_ok s)

@[simp] theorem kexchange_eq (kl : KLawful KI k) (t : Term) (s : Std.Usize) (p : Term) :
    KI.exchange k t s p = ok (exchF kl t s p) :=
  Classical.choose_spec (kl.exchange_ok t s p)

/-! ## The dialer's first step -/

/-- The transcript that a dialer with ephemeral key `e` signs. -/
def dialSignedK (early : Bool) (transcript : Term) (now : Std.U64) (dialer : Signer)
    (listener : Term) (e : Term) : Term :=
  let opened := Term.Commit (Term.Commit transcript (.Time now)) listener
  let named := if early then Term.Commit opened (.Identity (.Key dialer)) else opened
  Term.Commit named e

/-- The transcript that a dialer with ephemeral key `e` keeps. -/
def dialKeptK (early : Bool) (transcript : Term) (now : Std.U64) (dialer : Signer)
    (listener : Term) (e : Term) : Term :=
  let signed := dialSignedK early transcript now dialer listener e
  if early then signed else Term.Commit signed (.Identity (.Key dialer))

theorem kdial_start_eq (kl : KLawful KI k) (early : Bool) (transcript : Term) (now : Std.U64)
    (window : rules.Window) (dialer : Signer) (listener : Term) (secret : Std.Usize) :
    rules.dial_start NT KI Signer.Insts.Commonware_verification_sakeRulesIdentityTermTerm (HP HI A)
      Draw.Insts.Commonware_verification_sakeRulesFreshUsize () k
      { early, transcript, now, window, signer := dialer,
        peer := { hash := h, identity := listener } } secret =
    RustM.ok (secret, dialKeptK early transcript now dialer listener (pubF kl secret),
      { time_ms := now, epk := pubF kl secret,
        sig := .Signature (.Key dialer)
          (dialSignedK early transcript now dialer listener (pubF kl secret)) }) := by
  cases early <;> simp [rules.dial_start, dialKeptK, dialSignedK, kpublic_eq kl]

/-! ## The listener's first step -/

/-- The transcript that a listener with ephemeral key `e` signs. -/
def listenSignedK (early : Bool) (transcript : Term) (now : Std.U64) (listener : Signer)
    (dialer : Term) (e : Term) (msg : rules.Syn Term Term) : Term :=
  let opening := listenOpening early transcript listener dialer msg
  let named := if early then opening else Term.Commit opening dialer
  Term.Commit (Term.Commit named (.Time now)) e

/-- What a listener's first step returns on the hashed instance under the key exchange. -/
noncomputable def kListenStart (law : Lawful HI A h) (kl : KLawful KI k) (early : Bool)
    (transcript : Term) (now : Std.U64) (window : rules.Window) (listener : Signer)
    (dialer : Term) (secret : Std.Usize) (msg : rules.Syn Term Term) :
    core.result.Result (Term × rules.SynAck Term Term D) rules.Rejection :=
  if inside window msg.time_ms then
    if hverifies law dialer (listenOpening early transcript listener dialer msg) msg.sig then
      let signed := listenSignedK early transcript now listener dialer (pubF kl secret) msg
      let r := exchF kl signed secret msg.epk
      if r.1 then
        .Ok (r.2,
          { time_ms := now, epk := pubF kl secret, sig := .Signature (.Key listener) signed,
            confirmation := digestF law (.Code r.2 listenerTag) })
      else .Err .Ephemeral
    else .Err .Signature
  else .Err .Timestamp

theorem klisten_start_eq (law : Lawful HI A h) (kl : KLawful KI k) (early : Bool)
    (transcript : Term) (now : Std.U64) (window : rules.Window) (listener : Signer)
    (dialer : Term) (secret : Std.Usize) (msg : rules.Syn Term Term) :
    rules.listen_start NT KI (HC HI A) Signer.Insts.Commonware_verification_sakeRulesIdentityTermTerm (HP HI A)
      Draw.Insts.Commonware_verification_sakeRulesFreshUsize () k { hash := h }
      { early, transcript, now, window, signer := listener,
        peer := { hash := h, identity := dialer } } secret msg =
    RustM.ok (kListenStart law kl early transcript now window listener dialer secret msg) := by
  simp only [rules.listen_start, contains_ok, kListenStart]
  by_cases hw : inside window msg.time_ms
  · by_cases hv : hverifies law dialer (listenOpening early transcript listener dialer msg)
        msg.sig = true
    · rcases hr : exchF kl (listenSignedK early transcript now listener dialer (pubF kl secret) msg)
          secret msg.epk with ⟨b, t⟩
      cases early <;> cases b <;>
        simp_all [listenOpening, listenSignedK, keyed_verify_ok law, hconfirmation_l2d law]
    · cases early <;> simp_all [listenOpening, keyed_verify_ok law]
  · simp [hw]

/-- A listener whose secret must not be drawn fails exactly when it would accept. -/
theorem klisten_start_unavailable (law : Lawful HI A h) (early : Bool) (transcript : Term)
    (now : Std.U64) (window : rules.Window) (listener : Signer) (dialer : Term)
    (msg : rules.Syn Term Term) :
    rules.listen_start NT KI (HC HI A) Signer.Insts.Commonware_verification_sakeRulesIdentityTermTerm (HP HI A)
      Unavailable.Insts.Commonware_verification_sakeRulesFreshUsize () k { hash := h }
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

/-! ## The dialer's last step -/

/-- What a dialer's last step returns on the hashed instance under the key exchange. -/
noncomputable def kDialEnd (law : Lawful HI A h) (kl : KLawful KI k) (secret : Std.Usize)
    (transcript listener : Term) (window : rules.Window) (msg : rules.SynAck Term Term D) :
    core.result.Result (D × Term) rules.Rejection :=
  if inside window msg.time_ms then
    if hverifies law listener (hDialSignedBack transcript msg) msg.sig then
      let r := exchF kl (hDialSignedBack transcript msg) secret msg.epk
      if r.1 then
        if bytesF law msg.confirmation = viewF law (.Code r.2 listenerTag) then
          .Ok (digestF law (.Code r.2 dialerTag), r.2)
        else .Err .Confirmation
      else .Err .Ephemeral
    else .Err .Signature
  else .Err .Timestamp

theorem kdial_end_eq (law : Lawful HI A h) (kl : KLawful KI k) (secret : Std.Usize)
    (transcript listener : Term) (window : rules.Window) (msg : rules.SynAck Term Term D) :
    rules.dial_end NT KI (HC HI A) (HP HI A) () k { hash := h } secret transcript
      { hash := h, identity := listener } window msg =
    RustM.ok (kDialEnd law kl secret transcript listener window msg) := by
  simp only [rules.dial_end, contains_ok, kDialEnd]
  by_cases hw : inside window msg.time_ms
  · by_cases hv : hverifies law listener (hDialSignedBack transcript msg) msg.sig = true
    · rcases hr : exchF kl (hDialSignedBack transcript msg) secret msg.epk with ⟨b, t⟩
      cases b <;> simp_all [hDialSignedBack, keyed_verify_ok law, hconfirmation_l2d law,
        hconfirmation_d2l law, hsame_ok law]
      split_ifs <;> simp_all
    · simp_all [hDialSignedBack, keyed_verify_ok law]
  · simp [hw]

end
end commonware_verification_sake.formal
