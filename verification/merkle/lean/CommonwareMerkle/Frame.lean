module

public import CommonwareMerkle.Gen.Funs
public import CommonwareVerification.Slice

/-! # The encoding of keyless operations

Specs of `storage/src/qmdb/operation/frame.rs` and `storage/src/qmdb/formal/environment/harness.rs`, and
proofs of the claims in `storage/src/qmdb/formal/claims.rs`. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.qmdb_formal
open formal_hash (bytes_eq same)
open claims.terms environment.harness

/-! ## The encodings as lists -/

/-- A keyless operation, given by the encodings of its parts. -/
abbrev Op := frame.Keyless (alloc.vec.Vec Std.U8) (alloc.vec.Vec Std.U8)

/-- The variable encoding of a keyless operation. -/
def encV : Op → List Std.U8
  | .Append v => 4#u8 :: v.val
  | .Commit (some m) f => 0#u8 :: 1#u8 :: (m.val ++ f.val)
  | .Commit none f => 0#u8 :: 0#u8 :: f.val

/-- The fixed encoding of a keyless operation, for values of `n` bytes. -/
def encF (n : Nat) : Op → List Std.U8
  | .Append v => 4#u8 :: (v.val ++ List.replicate 9 0#u8)
  | .Commit (some m) f => 0#u8 :: 1#u8 :: (m.val ++ f.val)
  | .Commit none f => 0#u8 :: 0#u8 :: (List.replicate n 0#u8 ++ f.val)

/-- Every part of the operation has at most a quarter of `Usize.max` bytes. -/
def Fits : Op → Prop
  | .Append v => v.length ≤ Usize.max / 4
  | .Commit (some m) f => m.length ≤ Usize.max / 4 ∧ f.length ≤ Usize.max / 4
  | .Commit none f => f.length ≤ Usize.max / 4

/-- The parts of the operation have the sizes of the fixed encoding. -/
def FixedSizes (n : Nat) : Op → Prop
  | .Append v => v.length = n
  | .Commit (some m) f => m.length = n ∧ f.length = 8
  | .Commit none f => f.length = 8

/-- Two commits carry metadata of which one is a prefix of the other. -/
def Conflict : Op → Op → Prop
  | .Commit (some x) _, .Commit (some y) _ => x.val <+: y.val ∨ y.val <+: x.val
  | _, _ => False

/-! ## Collecting bytes -/

@[step] theorem push_all_loop.spec (bytes : alloc.vec.Vec Std.U8) (part : Slice Std.U8)
    (i : Std.Usize) (le : i.val ≤ part.length)
    (room : bytes.length + (part.length - i.val) < Usize.max) :
    push_all_loop bytes part i ⦃ r => r.val = bytes.val ++ part.val.drop i.val ⦄ := by
  unfold push_all_loop
  step*
  · simp_all; scalar_tac
  · rw [r_post, bytes1_post, i3_post, i2_post,
      List.drop_eq_getElem_cons (i := i.val) (by scalar_tac)]
    simp
  · have : part.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le this]
termination_by part.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem put_u8.spec (s : ByteSink) (b : Std.U8) (room : s.bytes.length < Usize.max) :
    ByteSink.Insts.Commonware_verification_merkleFrameSink.put_u8 s b ⦃ r =>
      r.bytes.val = s.bytes.val ++ [b] ⦄ := by
  unfold ByteSink.Insts.Commonware_verification_merkleFrameSink.put_u8
  step*

@[step] theorem put_zeros_loop.spec (s : ByteSink) (count i : Std.Usize) (le : i.val ≤ count.val)
    (room : s.bytes.length + (count.val - i.val) < Usize.max) :
    ByteSink.Insts.Commonware_verification_merkleFrameSink.put_zeros_loop s count i ⦃ r =>
      r.bytes.val = s.bytes.val ++ List.replicate (count.val - i.val) 0#u8 ⦄ := by
  unfold ByteSink.Insts.Commonware_verification_merkleFrameSink.put_zeros_loop
  step*
  · simp_all; scalar_tac
  · have : count.val - i.val = (count.val - (i.val + 1)) + 1 := by scalar_tac
    rw [r_post, v_post, i1_post, this, List.replicate_succ]
    simp
  · have : count.val - i.val = 0 := by scalar_tac
    simp [this]
termination_by count.val - i.val
decreasing_by scalar_decr_tac

@[step] theorem put_zeros.spec (s : ByteSink) (count : Std.Usize)
    (room : s.bytes.length + count.val < Usize.max) :
    ByteSink.Insts.Commonware_verification_merkleFrameSink.put_zeros s count ⦃ r =>
      r.bytes.val = s.bytes.val ++ List.replicate count.val 0#u8 ⦄ := by
  unfold ByteSink.Insts.Commonware_verification_merkleFrameSink.put_zeros
  simpa using put_zeros_loop.spec s count 0#usize (by simp) (by simpa using room)

@[step] theorem write_to.spec (part : alloc.vec.Vec Std.U8) (s : ByteSink)
    (room : s.bytes.length + part.length < Usize.max) :
    alloc.vec.VecU8.Insts.Commonware_verification_merkleFramePartByteSink.write_to part s ⦃ r =>
      r.bytes.val = s.bytes.val ++ part.val ⦄ := by
  unfold alloc.vec.VecU8.Insts.Commonware_verification_merkleFramePartByteSink.write_to push_all
  step*
  · simpa [alloc.vec.Vec.deref] using room
  · simp_all [alloc.vec.Vec.deref]

/-! ## The encodings -/

@[step] theorem part_fits.spec (v : Slice Std.U8) :
    part_fits v ⦃ r => (r = true ↔ v.length ≤ Usize.max / 4) ⦄ := by
  unfold part_fits
  step*

@[step] theorem fits.spec (op : Op) : fits op ⦃ r => (r = true ↔ Fits op) ⦄ := by
  unfold fits
  rcases op with v | ⟨_ | m, f⟩ <;> simp only [] <;> step* <;>
    simp_all [Fits, alloc.vec.Vec.deref]

@[step] theorem fixed_sizes.spec (op : Op) (n : Std.Usize) :
    fixed_sizes op n ⦃ r => (r = true ↔ (n.val ≤ Usize.max / 4 ∧ FixedSizes n.val op)) ⦄ := by
  unfold fixed_sizes
  rcases op with v | ⟨_ | m, f⟩ <;> simp only [] <;> step* <;>
    simp_all [FixedSizes, core.num.Usize.MAX] <;> scalar_tac

@[step] theorem is_commit.spec (op : Op) :
    is_commit op ⦃ r => (r = true ↔ ∃ m f, op = .Commit m f) ⦄ := by
  unfold is_commit
  rcases op with v | ⟨m, f⟩ <;> simp

@[step] theorem variable.spec (op : Op) (fit : Fits op) :
    «variable» op ⦃ r => r.val = encV op ⦄ := by
  unfold «variable» frame.keyless_variable frame.append_variable frame.commit_variable
    frame.commit_payload_variable frame.metadata
  rcases op with v | ⟨_ | m, f⟩ <;> simp only [Fits] at fit <;> simp only [] <;> step* <;>
    simp_all [encV, frame.APPEND, frame.COMMIT] <;> scalar_tac

@[step] theorem fixed.spec (op : Op) (n : Std.Usize) (fit : Fits op)
    (fn : n.val ≤ Usize.max / 4) :
    fixed op n ⦃ r => r.val = encF n.val op ⦄ := by
  unfold fixed frame.keyless_fixed frame.append_fixed frame.commit_fixed
    frame.commit_payload_fixed
  rcases op with v | ⟨_ | m, f⟩ <;> simp only [Fits] at fit <;> simp only [] <;> step* <;>
    simp_all [encF, frame.APPEND, frame.COMMIT, frame.FIXED_FLOOR_SIZE] <;> scalar_tac

/-! ## Injectivity of the encodings, as lists -/

theorem vec_eq_iff (a b : alloc.vec.Vec Std.U8) : a = b ↔ a.val = b.val :=
  alloc.vec.Vec.eq_iff a b

theorem encV_inj (a b : Op) (h : encV a = encV b) : a = b ∨ Conflict a b := by
  rcases a with va | ⟨_ | ma, fa⟩ <;> rcases b with vb | ⟨_ | mb, fb⟩ <;>
    simp [encV, Conflict, vec_eq_iff] at h ⊢
  · exact h
  · exact h
  · right
    rcases List.append_eq_append_iff.mp h with ⟨t, hb, -⟩ | ⟨t, ha, -⟩
    · exact Or.inl ⟨t, hb.symm⟩
    · exact Or.inr ⟨t, ha.symm⟩

theorem encF_inj (n : Nat) (a b : Op) (sa : FixedSizes n a) (sb : FixedSizes n b)
    (h : encF n a = encF n b) : a = b := by
  rcases a with va | ⟨_ | ma, fa⟩ <;> rcases b with vb | ⟨_ | mb, fb⟩ <;>
    simp [encF, FixedSizes, vec_eq_iff] at h sa sb ⊢
  · exact h
  · exact h
  · exact List.append_inj h (by rw [sa.1, sb.1])

/-! ## Comparing bytes -/

/-- `bytes_eq` decides equality. -/
@[step] theorem bytes_eq.spec (a b : Slice Std.U8) :
    bytes_eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold bytes_eq
  exact CommonwareVerification.slice_eq_u8.spec a b

theorem is_prefix_loop.spec (a b : Slice Std.U8) (i : Std.Usize) (len : a.length ≤ b.length)
    (le : i.val ≤ a.length) (prefix_eq : a.val.take i.val = b.val.take i.val) :
    is_prefix_loop a b i ⦃ r => (r = true ↔ a.val <+: b.val) ⦄ := by
  unfold is_prefix_loop
  step*
  · simp only [Bool.false_eq_true, false_iff]
    intro hp
    have lt : i.val < a.val.length := by scalar_tac
    have := hp.getElem lt
    have differ : ¬i2 = i3 := by simpa using ‹(i2 != i3) = true›
    exact differ (by rw [i2_post, i3_post, this])
  · have same : i2 = i3 := UScalar.eq_of_val_eq (by simpa using ‹¬(i2 != i3) = true›)
    have lt : i.val < a.val.length := by scalar_tac
    have ltb : i.val < b.val.length := by scalar_tac
    rw [i4_post, List.take_add_one, List.take_add_one, prefix_eq]
    simp [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem ltb, ← i2_post, ← i3_post,
      same]
  · have done : a.length ≤ i.val := by scalar_tac
    rw [List.take_of_length_le done] at prefix_eq
    simp only [true_iff]
    rw [List.prefix_iff_eq_take, prefix_eq]
    congr 1
    scalar_tac
termination_by a.length - i.val
decreasing_by scalar_decr_tac

/-- `is_prefix` decides whether one list is a prefix of the other. -/
@[step] theorem is_prefix.spec (a b : Slice Std.U8) :
    is_prefix a b ⦃ r => (r = true ↔ a.val <+: b.val) ⦄ := by
  unfold is_prefix
  simp only []
  split
  · simp only [Std.WP.spec_ok, Bool.false_eq_true, false_iff]
    intro hp
    have := hp.length_le
    scalar_tac
  · exact is_prefix_loop.spec a b 0#usize (by scalar_tac) (by simp) (by simp)

theorem slice_eq_iff (a b : Slice Std.U8) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, Slice.ext a b⟩

theorem deref_eq_iff (a b : alloc.vec.Vec Std.U8) :
    alloc.vec.Vec.deref a = alloc.vec.Vec.deref b ↔ a = b := by
  rw [slice_eq_iff, vec_eq_iff]
  simp [alloc.vec.Vec.deref]

/-- `same_operation` decides equality. -/
@[step] theorem same_operation.spec (a b : Op) :
    same_operation a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold same_operation
  rcases a with va | ⟨_ | ma, fa⟩ <;> rcases b with vb | ⟨_ | mb, fb⟩ <;> simp only [] <;>
    (try step*) <;> simp_all [deref_eq_iff]

/-- `prefix_conflict` decides whether two commits carry metadata of which one is a prefix of
the other. -/
@[step] theorem prefix_conflict.spec (a b : Op) :
    prefix_conflict a b ⦃ r => (r = true ↔ Conflict a b) ⦄ := by
  unfold prefix_conflict
  rcases a with va | ⟨_ | ma, fa⟩ <;> rcases b with vb | ⟨_ | mb, fb⟩ <;> simp only [] <;>
    (try step*) <;> simp_all [Conflict, alloc.vec.Vec.deref]

/-! ## The claims -/

theorem variable_injective_true (input : claims.inputs.VariableInjective) :
    claims.variable_injective input ⦃ r => r = true ⦄ := by
  obtain ⟨oa, ob⟩ := input
  unfold claims.variable_injective
  dsimp only
  step*
  have h : encV oa = encV ob := by
    have := congrArg Slice.val (b3_post.mp (by assumption))
    simpa [alloc.vec.Vec.deref, v_post, v1_post] using this
  rcases encV_inj oa ob h with same | conflict
  all_goals simp_all

theorem fixed_injective_true (input : claims.inputs.FixedInjective) :
    claims.fixed_injective input ⦃ r => r = true ⦄ := by
  obtain ⟨n, oa, ob⟩ := input
  unfold claims.fixed_injective
  dsimp only
  step*
  by_cases hb5 : b5 = true
  · exfalso
    have h : encF n.val oa = encF n.val ob := by
      have := congrArg Slice.val (b5_post.mp hb5)
      simpa [alloc.vec.Vec.deref, v_post, v1_post] using this
    have := encF_inj n.val oa ob (by simp_all) (by simp_all) h
    exact ‹¬b4 = true› (b4_post.mpr this)
  · simp_all

end commonware_verification_merkle.qmdb_formal
