module
public import CommonwareSake.Run

/-! # An insecure SAKE admits a man in the middle

Proves `unbound_keys_admit_man_in_the_middle` of
`cryptography/src/handshake/sake/formal/claims.rs`: on the instance `Unbound`, whose transcripts do
not commit ephemeral keys, the attacker of `man_in_the_middle` gets both peers to finish with
different secret transcripts and computes both. Checked; nothing here is trusted. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std
open formal.model.terms formal.model.attacker formal.model.instance formal.model.trace formal.harness
@[expose] public section

section
open Unbound.Insts.Commonware_verification_sakeRulesTermsTermTermTermUsize

@[simp] theorem unbound_time_ok (t : Term) (ms : Std.U64) :
    time () t ms = RustM.ok (.Commit t (.Time ms)) := by
  simp [time]

@[simp] theorem unbound_ephemeral_ok (t k : Term) : ephemeral () t k = RustM.ok t := by
  simp [ephemeral]

@[simp] theorem unbound_public_ok (n : Std.Usize) : «public» () n = RustM.ok (.Ephemeral n) := by
  simp [«public»]

@[simp] theorem unbound_exchange_ok (t : Term) (n : Std.Usize) (peer : Term) :
    exchange () t n peer = RustM.ok (true, .Commit t (dh n peer)) := by
  simp [exchange]

@[simp] theorem unbound_confirmation_l2d (t : Term) :
    confirmation () t listenerLabel = RustM.ok (.Code t listenerTag) := by
  simp [confirmation]

@[simp] theorem unbound_confirmation_d2l (t : Term) :
    confirmation () t dialerLabel = RustM.ok (.Code t dialerTag) := by
  simp [confirmation]

@[simp] theorem unbound_same_ok (a b : Term) : same () a b = RustM.ok (decide (a = b)) := by
  simp [same]

end

/-- A push onto a vector with room. -/
theorem push_eq {α : Type} (v : RVec α) (x : α) (h : v.val.length < Usize.max) :
    alloc.vec.Vec.push v x = RustM.ok (alloc.vec.Vec.from (v.val ++ [x]) (by simp; omega)) := by
  obtain ⟨w, hw, hv⟩ := vec_push_ok v x h
  rw [hw]
  congr 1
  apply alloc.vec.Vec.ext
  simp [hv]

/-! ## The steps on `Unbound` -/

/-- The transcript that a dialer signs on `Unbound`: its timestamp, the listener, and, in V1, its
own identity, but no ephemeral key. -/
def uSigned (early : Bool) (transcript : Term) (now : Std.U64) (dialer : Signer)
    (listener : Term) : Term :=
  let opened := Term.Commit (Term.Commit transcript (.Time now)) listener
  if early then Term.Commit opened (.Identity (.Key dialer)) else opened

/-- The transcript that a dialer keeps on `Unbound`: what it signed, then in V0 its identity. -/
def uKept (early : Bool) (transcript : Term) (now : Std.U64) (dialer : Signer)
    (listener : Term) : Term :=
  let signed := uSigned early transcript now dialer listener
  if early then signed else Term.Commit signed (.Identity (.Key dialer))

/-- A dialer's first step on `Unbound`. -/
theorem u_dial_start_eq (early : Bool) (transcript : Term) (now : Std.U64)
    (window : rules.Window) (dialer : Signer) (listener : Term) (secret : Std.Usize) :
    rules.dial_start Unbound.Insts.Commonware_verification_sakeRulesTermsTermTermTermUsize
      Signer.Insts.Commonware_verification_sakeRulesIdentityTermTerm
      Term.Insts.Commonware_verification_sakeRulesPeerTermTerm
      Draw.Insts.Commonware_verification_sakeRulesFreshUsize ()
      { early, transcript, now, window, signer := dialer, peer := listener } secret =
    RustM.ok (secret, uKept early transcript now dialer listener,
      { time_ms := now, epk := .Ephemeral secret,
        sig := .Signature (.Key dialer) (uSigned early transcript now dialer listener) }) := by
  cases early <;> simp [rules.dial_start, uKept, uSigned]

/-- The transcript under which a listener verifies the dialer's signature on `Unbound`. -/
def uOpening (early : Bool) (transcript : Term) (listener : Signer) (dialer : Term)
    (time : Std.U64) : Term :=
  let opened := Term.Commit (Term.Commit transcript (.Time time)) (.Identity (.Key listener))
  if early then Term.Commit opened dialer else opened

/-- The transcript that a listener signs on `Unbound`: the opening, in V0 the dialer's identity,
then its timestamp. -/
def uListenSigned (early : Bool) (transcript : Term) (now : Std.U64) (listener : Signer)
    (dialer : Term) (time : Std.U64) : Term :=
  let opening := uOpening early transcript listener dialer time
  Term.Commit (if early then opening else Term.Commit opening dialer) (.Time now)

/-- A listener's first step on `Unbound`, when the timestamp and the signature check. -/
theorem u_listen_start_eq (early : Bool) (transcript : Term) (now : Std.U64)
    (window : rules.Window) (listener : Signer) (dialer : Term) (secret : Std.Usize)
    (msg : rules.Syn Term Term) (hw : inside window msg.time_ms)
    (hv : verifies dialer (uOpening early transcript listener dialer msg.time_ms) msg.sig = true) :
    rules.listen_start Unbound.Insts.Commonware_verification_sakeRulesTermsTermTermTermUsize
      Signer.Insts.Commonware_verification_sakeRulesIdentityTermTerm
      Term.Insts.Commonware_verification_sakeRulesPeerTermTerm
      Draw.Insts.Commonware_verification_sakeRulesFreshUsize ()
      { early, transcript, now, window, signer := listener, peer := dialer } secret msg =
    let signed := uListenSigned early transcript now listener dialer msg.time_ms
    let agreed := Term.Commit signed (dh secret msg.epk)
    RustM.ok (.Ok (agreed,
      { time_ms := now, epk := .Ephemeral secret, sig := .Signature (.Key listener) signed,
        confirmation := .Code agreed listenerTag })) := by
  simp only [rules.listen_start, contains_ok]
  cases early <;> simp_all [uOpening, uListenSigned]

/-- A dialer's last step on `Unbound`, when the timestamp, the signature and the confirmation
check. -/
theorem u_dial_end_eq (secret : Std.Usize) (transcript listener : Term) (window : rules.Window)
    (msg : rules.SynAck Term Term Term) (hw : inside window msg.time_ms)
    (hv : verifies listener (.Commit transcript (.Time msg.time_ms)) msg.sig = true)
    (hc : msg.confirmation =
      .Code (.Commit (.Commit transcript (.Time msg.time_ms)) (dh secret msg.epk)) listenerTag) :
    rules.dial_end Unbound.Insts.Commonware_verification_sakeRulesTermsTermTermTermUsize
      Term.Insts.Commonware_verification_sakeRulesPeerTermTerm () secret transcript listener
      window msg =
    let agreed := Term.Commit (.Commit transcript (.Time msg.time_ms)) (dh secret msg.epk)
    RustM.ok (.Ok (.Code agreed dialerTag, agreed)) := by
  simp [rules.dial_end, contains_ok, hw, hv, hc]

/-- A listener's last step on `Unbound`. -/
theorem u_listen_end_eq (transcript confirmation : Term) :
    rules.listen_end Unbound.Insts.Commonware_verification_sakeRulesTermsTermTermTermUsize ()
      transcript confirmation =
    RustM.ok (if confirmation = .Code transcript dialerTag then some transcript else none) := by
  simp [rules.listen_end]

/-! ## The attack -/

/-- Whenever each peer's timestamp lies in the other's window, the attack succeeds. -/
theorem unbound_keys_admit_man_in_the_middle_true (ns : Std.U64) (early : Bool)
    (dialer listener dialerNow : Std.U64) (dialerWindow : rules.Window) (listenerNow : Std.U64)
    (listenerWindow : rules.Window) :
    formal.claims.unbound_keys_admit_man_in_the_middle ns early dialer listener dialerNow
      dialerWindow listenerNow listenerWindow = RustM.ok true := by
  simp only [formal.claims.unbound_keys_admit_man_in_the_middle, formal.claims.terms.inside]
  by_cases h1 : listenerWindow.start.val ≤ dialerNow.val
  · by_cases h2 : dialerNow.val < listenerWindow.end.val
    · by_cases h3 : dialerWindow.start.val ≤ listenerNow.val
      · by_cases h4 : listenerNow.val < dialerWindow.end.val
        · have hl : inside listenerWindow dialerNow := ⟨h1, h2⟩
          have hd : inside dialerWindow listenerNow := ⟨h3, h4⟩
          simp only [h1, h2, h3, h4, decide_true, ite_true, bind_ok, UScalar.le_equiv,
            UScalar.lt_equiv]
          -- The dialer starts and the attacker learns its Syn and the fresh values 2 and 3.
          simp only [formal.model.attacker.man_in_the_middle, formal.model.terms.identity, start_ok, bind_ok,
            u_dial_start_eq, clone_ok]
          simp (disch := (simp [alloc.vec.Vec.new]; try scalar_tac)) only [push_eq, bind_ok,
            derive_ok, deref_val,
            man_in_the_middle.closure.Insts.CoreOpsFunctionFnTupleUsizeBoxRecipe.call]
          simp
          -- The listener answers the Syn carrying Ephemeral 2, then the dialer accepts the SynAck
          -- carrying Ephemeral 3, and both secret transcripts are the attacker's.
          cases early <;> simp [pderive] <;>
            rw [u_listen_start_eq _ _ _ _ _ _ _ _ hl (by simp [verifies, uOpening, uSigned])] <;>
            simp [dh, u_listen_end_eq] <;>
            rw [u_dial_end_eq _ _ _ _ _ hd
              (by simp [verifies, uKept, uSigned, uListenSigned, uOpening])
              (by simp [dh, uKept, uSigned])] <;>
            simp [dh, uKept, uSigned, uListenSigned, uOpening]
        · simp [h1, h2, h3, h4]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

end
end commonware_verification_sake.formal
