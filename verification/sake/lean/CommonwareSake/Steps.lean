module
public import CommonwareSake.Native

/-! What the four production steps of `cryptography/src/handshake/sake/rules.rs` compute on the
symbolic instance. Checked. Each step is a Lean function on terms, and each lemma equates it with
the extracted step, so later proofs read terms instead of monadic code. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract
@[expose] public section

/-- Whether `time` lies in `window`. -/
def inside (window : rules.Window) (time : Std.U64) : Prop :=
  window.start.val ≤ time.val ∧ time.val < window.end.val

instance (window : rules.Window) (time : Std.U64) : Decidable (inside window time) := by
  unfold inside; infer_instance

/-- The context of a listener step, which the claims build from their input. -/
@[simp] theorem listen_context_ok {P : Type _} (listen : formal.claims.inputs.ListenStep) (peer : P) :
    formal.environment.harness.listen_context listen peer =
      RustM.ok ⟨listen.early, listen.transcript, listen.now, listen.window, listen.signer, peer⟩ := by
  simp [formal.environment.harness.listen_context, clone_ok]

theorem contains_ok (window : rules.Window) (time : Std.U64) :
    rules.Window.contains window time = RustM.ok (decide (inside window time)) := by
  unfold rules.Window.contains inside
  by_cases h : window.start.val ≤ time.val <;> simp [h]

/-- The transcript that both peers start from: the namespace, then the version. -/
def start (ns : Std.U64) (early : Bool) : Term := .Commit (.Name ns) (.Version early)

theorem start_ok (ns : Std.U64) (early : Bool) :
    formal.environment.model.symbolic.start ns early = RustM.ok (start ns early) := rfl

/-- Whether `transcript` is `p` with zero or more packets committed after it. -/
def extendsB (transcript p : Term) : Bool :=
  decide (transcript = p) ||
    match transcript with
    | .Commit before _ => extendsB before p
    | _ => false

theorem extends_ok (transcript p : Term) :
    formal.claims.terms.extends transcript p = RustM.ok (extendsB transcript p) := by
  induction transcript <;> rw [formal.claims.terms.extends, extendsB] <;> simp_all

theorem extendsB_self (t : Term) : extendsB t t = true := by
  rw [extendsB.eq_def, decide_eq_true rfl, Bool.true_or]

theorem extendsB_commit {b p : Term} (x : Term) (h : extendsB b p = true) :
    extendsB (.Commit b x) p = true := by
  rw [extendsB.eq_def]; simp [h]

/-! ## The dialer's first step -/

/-- The transcript that a dialer signs: its timestamp, the listener, and, in V1, its own
identity, then its ephemeral key. -/
def dialSigned (early : Bool) (transcript : Term) (now : Std.U64) (dialer : Signer)
    (listener : Term) (secret : Std.Usize) : Term :=
  let opened := Term.Commit (Term.Commit transcript (.Time now)) listener
  let named := if early then Term.Commit opened (.Identity (.Key dialer)) else opened
  Term.Commit named (.Ephemeral secret 0#u64)

/-- The transcript that a dialer keeps: what it signed, then in V0 its identity. -/
def dialKept (early : Bool) (transcript : Term) (now : Std.U64) (dialer : Signer)
    (listener : Term) (secret : Std.Usize) : Term :=
  let signed := dialSigned early transcript now dialer listener secret
  if early then signed else Term.Commit signed (.Identity (.Key dialer))

theorem dial_start_eq (early : Bool) (transcript : Term) (now : Std.U64) (window : rules.Window)
    (dialer : Signer) (listener : Term) (secret : Std.Usize) :
    rules.dial_start Native.Insts.Commonware_verification_sakeRulesTermsTermTermTermUsize
      Signer.Insts.Commonware_verification_sakeRulesIdentityTermTerm
      Term.Insts.Commonware_verification_sakeRulesPeerTermTerm
      Draw.Insts.Commonware_verification_sakeRulesFreshUsize ()
      { early, transcript, now, window, signer := dialer, peer := listener } secret =
    RustM.ok (secret, dialKept early transcript now dialer listener secret,
      { time_ms := now, epk := .Ephemeral secret 0#u64,
        sig := .Signature (.Key dialer) (dialSigned early transcript now dialer listener secret) })
    := by
  cases early <;> simp [rules.dial_start, dialKept, dialSigned]

/-! ## The listener's first step -/

/-- The transcript under which a listener verifies the dialer's signature. -/
def listenOpening (early : Bool) (transcript : Term) (listener : Signer) (dialer : Term)
    (msg : rules.Syn Term Term) : Term :=
  let opened := Term.Commit (Term.Commit transcript (.Time msg.time_ms)) (.Identity (.Key listener))
  let named := if early then Term.Commit opened dialer else opened
  Term.Commit named msg.epk

/-- The transcript that a listener signs: the opening, in V0 the dialer's identity, then its
timestamp and ephemeral key. -/
def listenSigned (early : Bool) (transcript : Term) (now : Std.U64) (listener : Signer)
    (dialer : Term) (secret : Std.Usize) (msg : rules.Syn Term Term) : Term :=
  let opening := listenOpening early transcript listener dialer msg
  let named := if early then opening else Term.Commit opening dialer
  Term.Commit (Term.Commit named (.Time now)) (.Ephemeral secret 0#u64)

/-- The secret transcript of a listener. -/
def listenSecret (early : Bool) (transcript : Term) (now : Std.U64) (listener : Signer)
    (dialer : Term) (secret : Std.Usize) (msg : rules.Syn Term Term) : Term :=
  Term.Commit (listenSigned early transcript now listener dialer secret msg) (dh secret msg.epk)

/-- What a listener's first step returns. -/
def listenStart (early : Bool) (transcript : Term) (now : Std.U64) (window : rules.Window)
    (listener : Signer) (dialer : Term) (secret : Std.Usize) (msg : rules.Syn Term Term) :
    core.result.Result (Term × rules.SynAck Term Term Term) rules.Rejection :=
  if inside window msg.time_ms then
    if verifies dialer (listenOpening early transcript listener dialer msg) msg.sig then
      if lowOrder msg.epk then .Err .Ephemeral
      else
        let agreed := listenSecret early transcript now listener dialer secret msg
        .Ok (agreed,
          { time_ms := now, epk := .Ephemeral secret 0#u64,
            sig := .Signature (.Key listener)
              (listenSigned early transcript now listener dialer secret msg),
            confirmation := .Code agreed listenerTag })
    else .Err .Signature
  else .Err .Timestamp

theorem listen_start_eq (early : Bool) (transcript : Term) (now : Std.U64)
    (window : rules.Window) (listener : Signer) (dialer : Term) (secret : Std.Usize)
    (msg : rules.Syn Term Term) :
    rules.listen_start Native.Insts.Commonware_verification_sakeRulesTermsTermTermTermUsize
      Signer.Insts.Commonware_verification_sakeRulesIdentityTermTerm
      Term.Insts.Commonware_verification_sakeRulesPeerTermTerm
      Draw.Insts.Commonware_verification_sakeRulesFreshUsize ()
      { early, transcript, now, window, signer := listener, peer := dialer } secret msg =
    RustM.ok (listenStart early transcript now window listener dialer secret msg) := by
  simp only [rules.listen_start, contains_ok, listenStart]
  by_cases hw : inside window msg.time_ms
  · by_cases hl : lowOrder msg.epk <;>
      cases early <;> simp [hw, hl, listenOpening, listenSigned, listenSecret]
  · simp [hw]

/-- A listener whose secret must not be drawn fails exactly when it would accept. -/
theorem listen_start_unavailable (early : Bool) (transcript : Term) (now : Std.U64)
    (window : rules.Window) (listener : Signer) (dialer : Term) (msg : rules.Syn Term Term) :
    rules.listen_start Native.Insts.Commonware_verification_sakeRulesTermsTermTermTermUsize
      Signer.Insts.Commonware_verification_sakeRulesIdentityTermTerm
      Term.Insts.Commonware_verification_sakeRulesPeerTermTerm
      Unavailable.Insts.Commonware_verification_sakeRulesFreshUsize ()
      { early, transcript, now, window, signer := listener, peer := dialer } () msg =
    if inside window msg.time_ms then
      if verifies dialer (listenOpening early transcript listener dialer msg) msg.sig then
        RustM.fail .panic
      else RustM.ok (.Err .Signature)
    else RustM.ok (.Err .Timestamp) := by
  simp only [rules.listen_start, contains_ok]
  by_cases hw : inside window msg.time_ms
  · cases early <;>
      simp [hw, listenOpening, Unavailable.Insts.Commonware_verification_sakeRulesFreshUsize.draw]
  · simp [hw]

/-! ## The last steps -/

/-- The transcript under which a dialer verifies the listener's signature. -/
def dialSignedBack (transcript : Term) (msg : rules.SynAck Term Term Term) : Term :=
  Term.Commit (Term.Commit transcript (.Time msg.time_ms)) msg.epk

/-- The secret transcript of a dialer. -/
def dialSecret (secret : Std.Usize) (transcript : Term) (msg : rules.SynAck Term Term Term) :
    Term :=
  Term.Commit (dialSignedBack transcript msg) (dh secret msg.epk)

/-- What a dialer's last step returns. -/
def dialEnd (secret : Std.Usize) (transcript listener : Term) (window : rules.Window)
    (msg : rules.SynAck Term Term Term) :
    core.result.Result (Term × Term) rules.Rejection :=
  if inside window msg.time_ms then
    if verifies listener (dialSignedBack transcript msg) msg.sig then
      if lowOrder msg.epk then .Err .Ephemeral
      else
        let agreed := dialSecret secret transcript msg
        if msg.confirmation = .Code agreed listenerTag then .Ok (.Code agreed dialerTag, agreed)
        else .Err .Confirmation
    else .Err .Signature
  else .Err .Timestamp

theorem dial_end_eq (secret : Std.Usize) (transcript listener : Term) (window : rules.Window)
    (msg : rules.SynAck Term Term Term) :
    rules.dial_end Native.Insts.Commonware_verification_sakeRulesTermsTermTermTermUsize
      Term.Insts.Commonware_verification_sakeRulesPeerTermTerm () secret transcript listener window msg =
    RustM.ok (dialEnd secret transcript listener window msg) := by
  simp only [rules.dial_end, contains_ok, dialEnd]
  by_cases hw : inside window msg.time_ms
  · by_cases hl : lowOrder msg.epk <;> simp [hw, hl, dialSecret, dialSignedBack]
    split_ifs <;> simp_all
  · simp [hw]

/-- What a listener's last step returns. -/
def listenEnd (transcript confirmation : Term) : Option Term :=
  if confirmation = .Code transcript dialerTag then .some transcript else .none

theorem listen_end_eq (transcript confirmation : Term) :
    rules.listen_end Native.Insts.Commonware_verification_sakeRulesTermsTermTermTermUsize () transcript
      confirmation =
    RustM.ok (listenEnd transcript confirmation) := by
  simp [rules.listen_end, listenEnd]

end
end commonware_verification_sake.formal
