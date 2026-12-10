module
public import CommonwareSake.Gen.Funs
public import CommonwareVerification.Result

/-! What the extracted symbolic instance of
`cryptography/src/handshake/sake/formal/environment/model/instance.rs` computes. Checked. Each lemma equates an extracted function with the term it returns, so that
proofs about the handshake read terms instead of monadic code. -/

namespace commonware_verification_sake.formal
open Aeneas Aeneas.Std CommonwareVerification
open formal.environment.model.symbolic formal.attacker formal.environment.model.instance formal.environment.model.trace formal.environment.harness formal.environment.extract
@[expose] public section

deriving instance DecidableEq for Term

/-- A branch between two results is the result of the branch. -/
@[simp] theorem ite_ok {α} (c : Prop) [Decidable c] (a b : α) :
    (if c then RustM.ok a else RustM.ok b) = RustM.ok (if c then a else b) := by
  split_ifs <;> rfl

/-! ## Terms -/

@[simp] theorem clone_ok (t : Term) : Term.Insts.CoreCloneClone.clone t = RustM.ok t := by
  induction t <;> rw [Term.Insts.CoreCloneClone.clone] <;>
    simp_all [lift]


theorem if_and (p q : Prop) [Decidable p] [Decidable q] :
    (if p then RustM.ok (decide q) else RustM.ok false) = RustM.ok (decide (p ∧ q)) := by
  by_cases hp : p <;> simp [hp]

set_option maxHeartbeats 4000000 in
@[simp] theorem eq_ok (a b : Term) :
    Term.Insts.CoreCmpPartialEqTerm.eq a b = RustM.ok (decide (a = b)) := by
  induction a generalizing b <;> cases b <;> rw [Term.Insts.CoreCmpPartialEqTerm.eq] <;>
    simp only [*, reduceCtorEq, decide_false, bind_ok, if_and, decide_eq_true_eq, Term.Name.injEq,
      Term.Version.injEq, Term.Label.injEq, Term.Time.injEq, Term.Fresh.injEq, Term.Key.injEq,
      Term.Identity.injEq, Term.Signature.injEq, Term.Ephemeral.injEq, Term.LowOrder.injEq,
      Term.Shared.injEq,
      Term.Exchange.injEq, Term.Commit.injEq, Term.Code.injEq]

@[simp] theorem ne_ok (a b : Term) :
    core.cmp.PartialEq.ne.trait_default Term.Insts.CoreCmpPartialEqTerm a b =
      RustM.ok (decide (a ≠ b)) := by
  have hs := core.cmp.PartialEq.ne.default.spec Term.Insts.CoreCmpPartialEqTerm.eq a b
    (by rw [eq_ok]; simp)
  simp only [core.cmp.PartialEq.ne.trait_default]
  generalize core.cmp.PartialEq.ne.default Term.Insts.CoreCmpPartialEqTerm.eq a b = m at hs ⊢
  cases m with
  | ret r => cases r <;> by_cases h : a = b <;> simp_all
  | _ => simp_all

theorem label_ok (s : Slice Std.U8) (h : 0 < s.length) :
    formal.environment.model.symbolic.label s =
      RustM.ok (Term.Label (s.val[s.length - 1]'(by simp at h ⊢; omega))) := by
  apply ok_of_spec
  unfold formal.environment.model.symbolic.label
  have hne : ¬ (Slice.len s = 0#usize) := by
    intro e; have := congrArg UScalar.val e; simp at this; scalar_tac
  simp only [hne, ite_false]
  step*
  rw [i3_post]; congr 2

/-- The slice of production's label `confirmation_l2d`. -/
def listenerLabel : Slice Std.U8 :=
  Array.to_slice (Array.make 16#usize [
    99#u8, 111#u8, 110#u8, 102#u8, 105#u8, 114#u8, 109#u8, 97#u8, 116#u8,
    105#u8, 111#u8, 110#u8, 95#u8, 108#u8, 50#u8, 100#u8])

/-- The slice of production's label `confirmation_d2l`. -/
def dialerLabel : Slice Std.U8 :=
  Array.to_slice (Array.make 16#usize [
    99#u8, 111#u8, 110#u8, 102#u8, 105#u8, 114#u8, 109#u8, 97#u8, 116#u8,
    105#u8, 111#u8, 110#u8, 95#u8, 100#u8, 50#u8, 108#u8])

@[simp] theorem listenerLabel_eq : rules.LABEL_CONFIRMATION_L2D = listenerLabel := by
  unfold rules.LABEL_CONFIRMATION_L2D; rfl

@[simp] theorem dialerLabel_eq : rules.LABEL_CONFIRMATION_D2L = dialerLabel := by
  unfold rules.LABEL_CONFIRMATION_D2L; rfl

/-- The term of the listener's label: its last byte, `d`. -/
abbrev listenerTag : Term := Term.Label 100#u8

/-- The term of the dialer's label: its last byte, `l`. -/
abbrev dialerTag : Term := Term.Label 108#u8

@[simp] theorem listenerLabel_term : formal.environment.model.symbolic.label listenerLabel = RustM.ok listenerTag := by
  rw [label_ok _ (by simp [listenerLabel, Array.to_slice])]
  rfl

@[simp] theorem dialerLabel_term : formal.environment.model.symbolic.label dialerLabel = RustM.ok dialerTag := by
  rw [label_ok _ (by simp [dialerLabel, Array.to_slice])]
  rfl

/-! ## The instance -/

/-- The secret that fresh value `n` shares with the public value `peer`, when `peer` is not of
small order. It reads an ephemeral key only through its fresh value, not its encoding. -/
def dh (n : Std.Usize) (peer : Term) : Term :=
  match peer with
  | .Ephemeral m _ => if n ≤ m then .Shared n m else .Shared m n
  | _ => .Exchange n peer

/-- Whether `peer` is a point of small order, with which an exchange is not contributory. -/
def lowOrder (peer : Term) : Bool :=
  match peer with
  | .LowOrder _ => true
  | _ => false

@[simp] theorem class_ok (peer : Term) :
    formal.environment.model.symbolic.class peer =
      RustM.ok (match peer with
        | .Ephemeral n _ => .Ephemeral n 0#u64
        | .LowOrder _ => .LowOrder 0#u64
        | _ => peer) := by
  cases peer <;> simp [formal.environment.model.symbolic.class]

@[simp] theorem shared_ok (n : Std.Usize) (peer : Term) :
    formal.environment.model.symbolic.shared n peer =
      RustM.ok (if lowOrder peer then none else some (dh n peer)) := by
  cases peer <;> simp [formal.environment.model.symbolic.shared, dh, lowOrder] <;> split_ifs <;> rfl

/-- Whether `signature` signs `transcript` for the identity `peer`. -/
def verifies (peer transcript signature : Term) : Bool :=
  match peer, signature with
  | .Identity key, .Signature key' message => decide (key = key' ∧ message = transcript)
  | _, _ => false

@[simp] theorem commit_ok (t p : Term) :
    formal.environment.model.symbolic.commit t p = RustM.ok (.Commit t p) := by
  simp [formal.environment.model.symbolic.commit, core.mem.replace]

/-- The symbolic instance of each of production's traits. -/
abbrev NT := Native.Insts.Commonware_verification_sakeRulesTermsTermTerm
abbrev NE := Native.Insts.Commonware_verification_sakeRulesExchangeTermTermUsize
abbrev NC := Native.Insts.Commonware_verification_sakeRulesConfirmTermTerm

section
open Native.Insts.Commonware_verification_sakeRulesTermsTermTerm Native.Insts.Commonware_verification_sakeRulesExchangeTermTermUsize Native.Insts.Commonware_verification_sakeRulesConfirmTermTerm

@[simp] theorem time_ok (t : Term) (ms : Std.U64) :
    time () t ms = RustM.ok (.Commit t (.Time ms)) := by
  simp [time]

@[simp] theorem ephemeral_ok (t k : Term) : ephemeral () t k = RustM.ok (.Commit t k) := by
  simp [ephemeral]

@[simp] theorem public_ok (n : Std.Usize) : «public» () n = RustM.ok (.Ephemeral n 0#u64) := by
  simp [«public»]

@[simp] theorem exchange_ok (t : Term) (n : Std.Usize) (peer : Term) :
    exchange () t n peer =
      RustM.ok (if lowOrder peer then (false, t) else (true, .Commit t (dh n peer))) := by
  by_cases hl : lowOrder peer <;> simp [exchange, hl]

@[simp] theorem confirmation_l2d (t : Term) :
    confirmation () t listenerLabel = RustM.ok (.Code t listenerTag) := by
  simp [confirmation]

@[simp] theorem confirmation_d2l (t : Term) :
    confirmation () t dialerLabel = RustM.ok (.Code t dialerTag) := by
  simp [confirmation]

@[simp] theorem same_ok (a b : Term) : same () a b = RustM.ok (decide (a = b)) := by
  simp [same]

end

section
open Signer.Insts.Commonware_verification_sakeRulesIdentityTermTerm

@[simp] theorem signer_commit_ok (s : Signer) (t : Term) :
    Signer.Insts.Commonware_verification_sakeRulesIdentityTermTerm.commit s t =
      RustM.ok (.Commit t (.Identity (.Key s))) := by
  simp [Signer.Insts.Commonware_verification_sakeRulesIdentityTermTerm.commit, formal.environment.model.symbolic.identity]

@[simp] theorem sign_ok (s : Signer) (t : Term) :
    sign s t = RustM.ok (.Signature (.Key s) t) := by
  simp [sign]

end

section
open Term.Insts.Commonware_verification_sakeRulesPeerTermTerm

@[simp] theorem peer_commit_ok (peer t : Term) :
    Term.Insts.Commonware_verification_sakeRulesPeerTermTerm.commit peer t = RustM.ok (.Commit t peer) := by
  simp [Term.Insts.Commonware_verification_sakeRulesPeerTermTerm.commit]

@[simp] theorem verify_ok (peer t signature : Term) :
    verify peer t signature = RustM.ok (verifies peer t signature) := by
  cases peer <;> cases signature <;> simp [verify, verifies]

end

@[simp] theorem draw_ok (d : Draw) :
    Draw.Insts.Commonware_verification_sakeRulesFreshUsize.draw d = RustM.ok d := by
  simp [Draw.Insts.Commonware_verification_sakeRulesFreshUsize.draw]

end
end commonware_verification_sake.formal
