module

public import CommonwareCoding.Basic
import all Aeneas.Std.Scalar.SaturatingOps

/-! # The payload layout

What `canonical_shard_len`, `codeword_fits`, `prepare_data`, the model's `split` and
`extract_data` of `coding/src/reed_solomon/rules.rs` compute, as functions on lists, and that
`extract_data` inverts the layout `prepare_data` writes. Checked; nothing here is trusted. -/

set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_coding.formal.layout

/-- The byte `n mod 256`. -/
def byte (n : Nat) : Std.U8 := ⟨BitVec.ofNat 8 n⟩

/-- The four big-endian bytes of `n mod 2^32`. -/
def be4 (n : Nat) : List Std.U8 := [byte (n / 16777216), byte (n / 65536), byte (n / 256), byte n]

/-- The canonical shard width of a payload of `len` bytes over `k` shards, for payloads whose
prefixed length fits in a `usize`. -/
def canon (len k : Nat) : Nat :=
  let q := (len + 4 + k - 1) / k
  if q % 2 = 0 then q else q + 1

/-- The `k * w` bytes `prepare_data` writes for `d`: its length, itself, and zeros. -/
def layout (d : List Std.U8) (k w : Nat) : List Std.U8 :=
  be4 d.length ++ d ++ List.replicate (k * w - 4 - d.length) 0#u8

/-- The concatenation of the bytes of `shards`. -/
def flat (shards : List (alloc.vec.Vec Std.U8)) : List Std.U8 :=
  shards.flatMap (fun s => s.val)

/-! ## Arithmetic and bytes -/
theorem ceil_eq (P k : Nat) (hk : 0 < k) :
    (P + k - 1) / k = P / k + if P % k = 0 then 0 else 1 := by
  have h1 := Nat.div_add_mod P k
  have h2 := Nat.mod_lt P hk
  generalize P / k = q at *
  generalize P % k = r at *
  subst h1
  have e : k * q + r + k - 1 = (r + k - 1) + k * q := by omega
  rw [e, Nat.add_mul_div_left _ _ hk, Nat.add_comm q]
  congr 1
  split
  · subst_vars; simp only [Nat.zero_add]; exact Nat.div_eq_of_lt (by omega)
  · apply Nat.div_eq_of_lt_le <;> omega

theorem canon_spec (len k : Nat) (hk : 0 < k) :
    len + 4 ≤ k * canon len k ∧ canon len k % 2 = 0 ∧ 0 < canon len k ∧
      canon len k ≤ (len + 4 + k - 1) / k + 1 := by
  have h1 : len + 4 ≤ k * ((len + 4 + k - 1) / k) := by
    have := Nat.div_add_mod (len + 4 + k - 1) k
    have := Nat.mod_lt (len + 4 + k - 1) hk
    omega
  have h2 : 0 < (len + 4 + k - 1) / k := Nat.div_pos (by omega) hk
  unfold canon
  simp only
  split
  · omega
  · refine ⟨?_, by omega, by omega, le_refl _⟩
    rw [Nat.mul_add]; omega

theorem max_data_eq : rules.MAX_DATA = ok (4294967295#usize) := by
  unfold rules.MAX_DATA
  simp only [ok.injEq]
  apply UScalar.eq_of_val_eq
  simp [UScalar.cast_val_eq, core.num.U32.MAX]
  rcases System.Platform.numBits_eq with h | h <;> simp [h, U32.rMax, U32.numBits]

/-- `Usize.max / 2` is `isize::MAX` on every platform width. -/
theorem codeword_fits_spec (n w : Std.Usize) :
    rules.codeword_fits n w ⦃ b => (b = true ↔ n.val * w.val ≤ Usize.max / 2) ⦄ := by
  unfold rules.codeword_fits rules.MAX_CODEWORD_BYTES
  have hm : (IScalar.hcast UScalarTy.Usize core.num.Isize.MAX).val = Usize.max / 2 := by
    rw [IScalar.hcast_val_eq]
    rcases System.Platform.numBits_eq with h | h <;>
      simp [h, core.num.Isize.MAX, Isize.max, Isize.numBits, Usize.max, Usize.numBits]
  have hc := Usize.checked_mul_bv_spec n w
  simp only [lift, bind_tc_ok, Std.bind_ok]
  split at hc <;> rename_i h <;> simp only [h, Std.WP.spec_ok]
  · obtain ⟨-, hz, -⟩ := hc
    simp only [decide_eq_true_eq, UScalar.le_equiv, hz, hm]
  · simp only [Bool.false_eq_true, false_iff, not_le]
    have : Usize.max / 2 ≤ Usize.max := Nat.div_le_self _ _
    omega

theorem saturating_add_val (x y : Std.Usize) :
    (core.num.Usize.saturating_add x y).val = min Usize.max (x.val + y.val) := by
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat]
  have e : UScalar.max UScalarTy.Usize = Usize.max := by
    simp [UScalar.max, Usize.max, Usize.numBits]
  have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
    rw [← e]; simp only [UScalar.max]; have := Nat.one_le_two_pow (n := UScalarTy.Usize.numBits); omega
  rw [e]
  apply Nat.mod_eq_of_lt
  omega

/-- Below the saturation point, `canonical_shard_len` is `canon`. -/
theorem canonical_shard_len_spec (len k : Std.Usize) (hk : 0 < k.val)
    (hl : len.val + 4 < Usize.max) :
    rules.canonical_shard_len len k ⦃ r => r.val = canon len.val k.val ⦄ := by
  unfold rules.canonical_shard_len
  have hp : rules.PREFIX.val = 4 := by simp [rules.PREFIX]
  have hP : (core.num.Usize.saturating_add len rules.PREFIX).val = len.val + 4 := by
    rw [saturating_add_val, hp]; omega
  generalize core.num.Usize.saturating_add len rules.PREFIX = prefixed at hP
  simp only [lift, bind_tc_ok, Std.bind_ok]
  step*
  have hc := ceil_eq (len.val + 4) k.val hk
  rw [hP] at shard_len_post b_post
  have hle : (len.val + 4) / k.val ≤ len.val + 4 := Nat.div_le_self _ _
  have hq : (len.val + 4) / k.val + (if (len.val + 4) % k.val = 0 then 0 else 1) < Usize.max := by
    split
    · omega
    · have hk2 : 2 ≤ k.val := by
        rcases Nat.lt_or_ge k.val 2 with h | h
        · have : k.val = 1 := by omega
          simp_all
        · exact h
      have : (len.val + 4) / k.val ≤ (len.val + 4) / 2 := Nat.div_le_div_left hk2 (by omega)
      omega
  unfold canon
  simp only [hc]
  have hm : (b = true) ↔ (len.val + 4) % k.val = 0 := by rw [b_post]
  by_cases hb : b = true
  · rw [ite_eq_left (hm.mp hb)] at hq
    simp only [hb, hm.mp hb, ite_true, Nat.add_zero] at hq ⊢
    step*
    have h2 : ¬shard_len.val % 2 = 0 := by rwa [← b1_post]
    have h1 : (1#usize : Std.Usize).val = 1 := by simp
    rw [saturating_add_val, h1]
    split_ifs <;> omega
  · have hn : ¬(len.val + 4) % k.val = 0 := fun h => hb (hm.mpr h)
    rw [ite_eq_right hn] at hq
    simp only [hb, hn, Bool.false_eq_true, ite_false] at hq ⊢
    step*
    have h2 : ¬shard_len1.val % 2 = 0 := by rwa [← b1_post]
    have h1 : (1#usize : Std.Usize).val = 1 := by simp
    rw [saturating_add_val, h1]
    split_ifs <;> omega

/-! ## prepare_data -/
theorem byte_val (n : Nat) : (byte n).val = n % 256 := by
  show (BitVec.ofNat 8 n).toNat = _
  simp

theorem toLEBytes32 (b : BitVec 32) : b.toLEBytes = [b.setWidth 8, ((b >>> 8).setWidth 24).setWidth 8,
    ((((b >>> 8).setWidth 24) >>> 8).setWidth 16).setWidth 8,
    ((((((b >>> 8).setWidth 24) >>> 8).setWidth 16) >>> 8).setWidth 8).setWidth 8] := by
  rw [BitVec.toLEBytes, ite_eq_left (by decide)]
  rw [BitVec.toLEBytes, ite_eq_left (by decide)]
  rw [BitVec.toLEBytes, ite_eq_left (by decide)]
  rw [BitVec.toLEBytes, ite_eq_left (by decide)]
  rw [BitVec.toLEBytes, ite_eq_right (by decide)]

/-- `u32::to_be_bytes` writes `be4`. -/
theorem to_be_bytes_eq (x : Std.U32) :
    x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) = be4 x.val := by
  have : x.val = x.bv.toNat := rfl
  rw [this]
  generalize x.bv = b
  rw [BitVec.toBEBytes, toLEBytes32]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, be4]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl))) <;>
    apply UScalar.eq_of_val_eq <;> simp only [byte_val] <;> show BitVec.toNat _ = _ <;>
    simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] <;> omega

theorem or_shift8 (y x : Nat) (h : y < 256) : y ||| x <<< 8 = y + x * 256 := by
  rw [Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using h), Nat.shiftLeft_eq]; omega

theorem fromLEBytes_cons (x : BitVec 8) (l : List (BitVec 8)) :
    (BitVec.fromLEBytes (x :: l)).toNat = x.toNat + (BitVec.fromLEBytes l).toNat * 256 := by
  have hx := x.isLt
  simp only [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    List.length_cons]
  have hl := (BitVec.fromLEBytes l).isLt
  generalize (BitVec.fromLEBytes l) = F at hl ⊢
  have p : 2 ^ (8 * (l.length + 1)) = 2 ^ (8 * l.length) * 256 := by rw [Nat.mul_add, Nat.pow_add]
  have h1 : x.toNat % 2 ^ (8 * (l.length + 1)) = x.toNat := Nat.mod_eq_of_lt (by
    rw [p]; have := Nat.one_le_two_pow (n := 8 * l.length); simp at hx; omega)
  have h2 : F.toNat % 2 ^ (8 * (l.length + 1)) = F.toNat := Nat.mod_eq_of_lt (by rw [p]; omega)
  have h3 : F.toNat <<< 8 % 2 ^ (8 * (l.length + 1)) = F.toNat <<< 8 := by
    apply Nat.mod_eq_of_lt; rw [p, Nat.shiftLeft_eq]; omega
  rw [h1, h2, h3, or_shift8 _ _ (by simpa using hx)]

/-- `u32::from_be_bytes` reads the big-endian value of its four bytes. -/
theorem from_be_bytes_val (a b c d : Std.U8) :
    (BitVec.fromBEBytes ([a, b, c, d].map U8.bv)).toNat =
      a.val * 16777216 + b.val * 65536 + c.val * 256 + d.val := by
  rw [BitVec.fromBEBytes, BitVec.toNat_cast]
  show (BitVec.fromLEBytes [d.bv, c.bv, b.bv, a.bv]).toNat = _
  rw [fromLEBytes_cons, fromLEBytes_cons, fromLEBytes_cons, fromLEBytes_cons]
  have e : (BitVec.fromLEBytes ([] : List (BitVec 8))).toNat = 0 := rfl
  have ha : a.val = a.bv.toNat := rfl
  have hb : b.val = b.bv.toNat := rfl
  have hc : c.val = c.bv.toNat := rfl
  have hd : d.val = d.bv.toNat := rfl
  rw [e, ha, hb, hc, hd]
  omega

theorem prefix_slice (M : Nat) (b d : List Std.U8) (hb : b.length = 4) (h : d.length ≤ M) :
    ((List.replicate (M + 4) 0#u8).setSlice! 0 b).setSlice! 4 d =
      b ++ d ++ List.replicate (M - d.length) 0#u8 := by
  have h1 : (List.replicate (M + 4) 0#u8).setSlice! 0 b = b ++ List.replicate M 0#u8 := by
    simp [List.setSlice!, hb, List.drop_replicate]
  rw [h1]
  simp [List.setSlice!, hb, List.take_append, List.drop_append, List.drop_replicate,
    Nat.min_eq_left h]

theorem prepare_data_spec (data : Slice Std.U8) (k w : Std.Usize)
    (room : 4 + data.length ≤ k.val * w.val) (fits : k.val * w.val ≤ Usize.max)
    (short : data.length ≤ 4294967295) :
    rules.prepare_data SP data k w ⦃ v => v.val = layout data.val k.val w.val ⦄ := by
  have hp : rules.PREFIX.val = 4 := by simp [rules.PREFIX]
  unfold rules.prepare_data
  simp only [Shared0SliceU8.Insts.Commonware_verification_codingRulesPayload.remaining,
    Shared0SliceU8.Insts.Commonware_verification_codingRulesPayload.copy_into]
  step*
  · simp only [Slice.len_val] at *; scalar_tac
  · have hs3 : s3.len.val = data.length := by
      have := s3_post1; simp only [Slice.len_val] at *; scalar_tac
    have hx : x.val = data.val := by
      rw [x_post, hs3, List.slice]; simp [Slice.length]
    have hc : i1.val = data.length := by
      rw [i1_post, UScalar.cast_val_eq, Slice.len_val]; apply Nat.mod_eq_of_lt
      simp only [Slice.length] at short ⊢; simp; omega
    have hs2 : s2.val = be4 data.length := by
      rw [s2_post, s1_post, Array.val_to_slice, a_post, to_be_bytes_eq, hc]
    obtain ⟨M, hM⟩ : ∃ M, k.val * w.val = M + 4 := ⟨k.val * w.val - 4, by omega⟩
    rw [s4_post, s3_post2]
    show (Slice.setSlice! (index_mut_back s2).slice _ _).val = _
    simp only [Slice.setSlice!_val, hp, hx]
    have hv := s_post2 s2
    simp only [alloc.vec.Vec.val] at hv
    have hpv : padded.slice.val = padded.val := rfl
    rw [hv, hs2, hpv, padded_post, i_post, hM, prefix_slice M _ _ (by rfl) (by simp only [Slice.length] at room; omega)]
    simp [layout, hM]

/-! ## flat and split -/
theorem flat_nil : flat [] = [] := rfl
theorem flat_cons (x : alloc.vec.Vec Std.U8) (l : List (alloc.vec.Vec Std.U8)) :
    flat (x :: l) = x.val ++ flat l := by simp [flat]
theorem flat_append (a b : List (alloc.vec.Vec Std.U8)) : flat (a ++ b) = flat a ++ flat b := by
  simp [flat]

abbrev splitLoop := formal.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.split_loop

@[step] theorem split_loop_spec (padded : alloc.vec.Vec Std.U8) (k w : Std.Usize)
    (shards : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Std.Usize) (hi : i.val ≤ k.val)
    (len : padded.length = k.val * w.val) (hl : shards.length = i.val)
    (hw : ∀ x ∈ shards.val, x.length = w.val) (hf : flat shards.val = padded.val.take (i.val * w.val)) :
    splitLoop padded k w shards i ⦃ s =>
      s.length = k.val ∧ (∀ x ∈ s.val, x.length = w.val) ∧ flat s.val = padded.val ⦄ := by
  unfold splitLoop
  unfold formal.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.split_loop
  have hkw : (i.val + 1) * w.val ≤ k.val * w.val ∨ ¬ i.val < k.val := by
    by_cases h : i.val < k.val
    · left; exact Nat.mul_le_mul_right _ h
    · right; exact h
  step*
  · simp only [alloc.vec.Vec.length, shards1_post, List.length_append, List.length_singleton]
    simp only [alloc.vec.Vec.length] at hl
    omega
  · have hv : v.val = s.val := by rw [s_post]; simp [alloc.vec.Vec.val]
    intro x hx
    rw [shards1_post] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hw x hx
    · simp only [List.mem_singleton] at hx
      subst hx
      simp only [alloc.vec.Vec.length, hv]
      simp only [Slice.length] at s_post1
      rw [s_post1, i3_post, i1_post, i2_post, Nat.add_mul, Nat.one_mul]; omega
  · have hsl : s.val = List.slice i1.val i3.val padded.val := ‹_›
    rw [shards1_post, flat_append, hf, flat_cons, flat_nil, List.append_nil]
    show _ ++ Slice.val v.slice = _
    rw [← s_post, hsl, List.slice, i1_post, i3_post, i2_post, Nat.add_mul, Nat.one_mul,
      show i.val * w.val + w.val - i.val * w.val = w.val by omega, List.take_add]
  · have hik : i.val = k.val := by scalar_tac
    refine ⟨by simp only [alloc.vec.Vec.length] at hl ⊢; omega, hw, ?_⟩
    rw [hf, hik, ← len]
    exact List.take_of_length_le (le_refl _)
termination_by k.val - i.val
decreasing_by scalar_decr_tac

theorem split_spec {H C T P : Type _} (hi : formal.model.Hash H)
    (ci : formal.model.Commitment C T P) (model : formal.model.Model H C)
    (padded : alloc.vec.Vec Std.U8) (k w : Std.Usize) (len : padded.length = k.val * w.val) :
    (MB hi ci).split model padded k w ⦃ s =>
      s.length = k.val ∧ (∀ x ∈ s.val, x.length = w.val) ∧ flat s.val = padded.val ⦄ := by
  simp only [MB, formal.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple,
    formal.model.Model.Insts.Commonware_verification_codingRulesBackendVecU8ArrayU832Clause1_TreeClause1_ProofTuple.split]
  apply split_loop_spec padded k w _ 0#usize (by simp) len (by simp) (by simp) (by simp [flat])

theorem flat_inj (a b : List (alloc.vec.Vec Std.U8)) (w : Nat) (hw : 0 < w)
    (ha : ∀ x ∈ a, x.length = w) (hb : ∀ x ∈ b, x.length = w) (e : flat a = flat b) :
    a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y b =>
      have := hb y (by simp)
      rw [flat_nil, flat_cons] at e
      have := congrArg List.length e
      simp only [List.length_nil, List.length_append] at this
      simp only [alloc.vec.Vec.length] at *
      omega
  | cons x a ih =>
    cases b with
    | nil =>
      have := ha x (by simp)
      rw [flat_nil, flat_cons] at e
      have := congrArg List.length e
      simp only [List.length_nil, List.length_append] at this
      simp only [alloc.vec.Vec.length] at *
      omega
    | cons y b =>
      rw [flat_cons, flat_cons] at e
      have hx := ha x (by simp)
      have hy := hb y (by simp)
      obtain ⟨e1, e2⟩ := List.append_inj e (by simp only [alloc.vec.Vec.length] at hx hy; omega)
      rw [alloc.vec.Vec.ext x y e1, ih b (fun z hz => ha z (by simp [hz]))
        (fun z hz => hb z (by simp [hz])) e2]

/-! ## extract_data helpers -/
@[step] theorem zero_from_loop_spec (shard : Slice Std.U8) (p : Std.Usize) :
    rules.zero_from_loop shard p ⦃ b => (b = true ↔ ∀ x ∈ shard.val.drop p.val, x = 0#u8) ⦄ := by
  unfold rules.zero_from_loop
  step*
  · rename_i hp hne
    have hp' : p.val < shard.val.length := by scalar_tac
    simp only [bne_iff_ne, ne_eq] at hne
    rw [List.drop_eq_getElem_cons hp']
    simp only [Bool.false_eq_true, false_iff, List.mem_cons, forall_eq_or_imp, not_and]
    intro h; exact absurd (i1_post ▸ h) hne
  · have hp' : p.val < shard.val.length := by scalar_tac
    have hne : i1 = 0#u8 := UScalar.eq_of_val_eq (by simpa using ‹¬(i1 != 0#u8) = true›)
    rw [List.drop_eq_getElem_cons hp', b_post, p1_post]
    simp only [List.mem_cons, forall_eq_or_imp, ← i1_post, hne, true_and]
  · rename_i hp
    have hp' : shard.val.length ≤ p.val := by scalar_tac
    simp [List.drop_of_length_le hp']
termination_by shard.length - p.val
decreasing_by scalar_decr_tac

@[step] theorem widths_are_loop_spec {H C T P : Type _} (hi : formal.model.Hash H)
    (ci : formal.model.Commitment C T P) (model : formal.model.Model H C)
    (word : Slice (alloc.vec.Vec Std.U8)) (k w i : Std.Usize) (hk : k.val ≤ word.length) :
    rules.widths_are_loop (MB hi ci) model word k w i ⦃ b =>
      (b = true ↔ ∀ j (hj : j < word.length), i.val ≤ j → j < k.val → (word.val[j]'hj).length = w.val) ⦄ := by
  unfold rules.widths_are_loop
  step*
  · rename_i hik hne
    simp only [bne_iff_ne, ne_eq] at hne
    simp only [Bool.false_eq_true, false_iff, not_forall]
    have hiw : i.val < word.length := by scalar_tac
    refine ⟨i.val, hiw, le_refl _, by scalar_tac, ?_⟩
    intro h; apply hne
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, s_post]
    simpa [Slice.length, t_post] using h
  · have hne : s.val.length = w.val := by simpa using ‹¬(s.len != w) = true›
    rw [b_post, i2_post]
    have hw : t.length = w.val := by
      rw [s_post] at hne
      simpa using hne
    constructor
    · intro h j hj hij hjk
      rcases Nat.eq_or_lt_of_le hij with e | e
      · subst e; rw [← t_post]; exact hw
      · exact h j hj e hjk
    · intro h j hj hij hjk; exact h j hj (by omega) hjk
termination_by k.val - i.val
decreasing_by scalar_decr_tac

theorem flat_length (l : List (alloc.vec.Vec Std.U8)) (w : Nat) (hw : ∀ x ∈ l, x.length = w) :
    (flat l).length = l.length * w := by
  induction l with
  | nil => simp [flat_nil]
  | cons x l ih =>
    rw [flat_cons, List.length_append, ih (fun y hy => hw y (by simp [hy]))]
    have := hw x (by simp)
    simp only [alloc.vec.Vec.length] at this
    simp only [List.length_cons, Nat.succ_mul, this]; omega

theorem flat_getElem? (l : List (alloc.vec.Vec Std.U8)) (w : Nat) (hw : ∀ x ∈ l, x.length = w)
    (p : Nat) (hp : p < l.length * w) :
    (flat l)[p]? = (l[p / w]?).bind (fun x => x.val[p % w]?) := by
  induction l generalizing p with
  | nil => simp at hp
  | cons x l ih =>
    have hx := hw x (by simp)
    simp only [alloc.vec.Vec.length] at hx
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h | h
      · simp [h] at hp
      · exact h
    rw [flat_cons]
    by_cases hpw : p < w
    · rw [List.getElem?_append_left (by omega), Nat.div_eq_of_lt hpw, Nat.mod_eq_of_lt hpw]
      simp
    · obtain ⟨n, rfl⟩ : ∃ n, p = n + w := ⟨p - w, by omega⟩
      rw [List.getElem?_append_right (by omega), hx, Nat.add_sub_cancel,
        Nat.add_div_right _ hw0, Nat.add_mod_right, List.getElem?_cons_succ]
      apply ih (fun y hy => hw y (by simp [hy]))
      simp only [List.length_cons, Nat.succ_mul] at hp; omega

theorem chunk_step {α : Type _} (A s : List α) (E w : Nat) (hs : s.length = w) (hE : 4 ≤ E) :
    ((A ++ s).take E).drop 4 = (A.take E).drop 4 ++
      (s.drop (min (4 - A.length) w)).take (min (E - A.length) w - min (4 - A.length) w) := by
  rw [List.take_append, List.drop_append, List.length_take]
  congr 1
  rw [show 4 - min E A.length = 4 - A.length by omega, List.drop_take]
  by_cases hd : 4 - A.length < w
  · rw [show min (4 - A.length) w = 4 - A.length by omega, List.take_eq_take_iff, List.length_drop, hs]
    omega
  · rw [show min (4 - A.length) w = w by omega, List.drop_of_length_le (by omega),
      List.drop_of_length_le (by omega)]
    simp

theorem zero_step {α : Type _} (A s : List α) (E w : Nat) (hs : s.length = w) :
    (A ++ s).drop E = A.drop E ++ s.drop (min (E - A.length) w) := by
  rw [List.drop_append]
  congr 1
  by_cases h : E - A.length ≤ w
  · rw [Nat.min_eq_left h]
  · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]

@[step] theorem extend_from_slice_spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left_of_eq_true (eq_true h)]
  apply Std.WP.spec_bind (List.clone_spec (by intro x _; simp [core.clone.CloneU8, core.clone.impls.CloneU8.clone, liftFun1]))
  intro l hl
  simp [hl.1]

@[step] theorem byte_at_spec {H C T P : Type _} (hi : formal.model.Hash H)
    (ci : formal.model.Commitment C T P) (model : formal.model.Model H C)
    (word : Slice (alloc.vec.Vec Std.U8)) (k : Nat) (w p : Std.Usize) (hk : k ≤ word.length)
    (hw : ∀ x ∈ word.val.take k, x.length = w.val) (hp : p.val < k * w.val) :
    rules.byte_at (MB hi ci) model word w p ⦃ b => (flat (word.val.take k))[p.val]? = some b ⦄ := by
  have hw0 : 0 < w.val := by
    rcases Nat.eq_zero_or_pos w.val with h | h
    · simp [h] at hp
    · exact h
  have hpk : p.val / w.val < k := (Nat.div_lt_iff_lt_mul hw0).mpr hp
  have hlen : (word.val.take k).length = k := by simp [Slice.length] at hk; simp; omega
  have hmem : word.val[p.val / w.val]'(by simp [Slice.length] at hk; omega) ∈ word.val.take k := by
    rw [List.mem_iff_getElem]
    exact ⟨p.val / w.val, by omega, by simp⟩
  have hwt := hw _ hmem
  unfold rules.byte_at
  step*
  · simp only [s_post, Slice.length, basic.deref_val, t_post, i_post, i1_post]
    simp only [alloc.vec.Vec.length] at hwt
    rw [hwt]; exact Nat.mod_lt _ hw0
  · rw [flat_getElem? _ w.val hw _ (by rw [hlen]; exact hp)]
    have hq : p.val / w.val < word.val.length := by simp [Slice.length] at hk; omega
    rw [List.getElem?_take_of_lt hpk, List.getElem?_eq_getElem hq, Option.bind_some]
    simp only [alloc.vec.Vec.length] at hwt
    rw [List.getElem?_eq_getElem (by rw [hwt]; exact Nat.mod_lt _ hw0)]
    simp [b_post, s_post, t_post, i_post, i1_post]

/-- min (a - start) w, as copy_payload computes it. -/
def clamp (start a w : Std.Usize) : Result Std.Usize :=
  if start ≥ a then ok 0#usize
  else do
    let i1 ← a - start
    if i1 < w then ok i1 else ok w

@[step] theorem clamp_spec (start a w : Std.Usize) :
    clamp start a w ⦃ r => r.val = min (a.val - start.val) w.val ⦄ := by
  unfold clamp
  split
  · simp only [Std.WP.spec_ok]; scalar_tac
  · step*

/-- What `copy_payload` returns on the first `k` shards of `word`. -/
def copied (F : List Std.U8) (E : Nat) (o : Option (alloc.vec.Vec Std.U8)) : Prop :=
  match o with
  | none => ¬ ∀ x ∈ F.drop E, x = 0#u8
  | some d => d.val = (F.take E).drop 4 ∧ ∀ x ∈ F.drop E, x = 0#u8

@[step] theorem copy_payload_loop_spec {H C T P : Type _} (hi : formal.model.Hash H)
    (ci : formal.model.Commitment C T P) (model : formal.model.Model H C)
    (word : Slice (alloc.vec.Vec Std.U8)) (k w E : Std.Usize) (data : alloc.vec.Vec Std.U8)
    (i : Std.Usize) (hk : k.val ≤ word.length) (hw : ∀ x ∈ word.val.take k.val, x.length = w.val)
    (hE4 : 4 ≤ E.val) (hEk : E.val ≤ k.val * w.val) (hkw : k.val * w.val ≤ Usize.max)
    (hik : i.val ≤ k.val) (hd : data.val = ((flat (word.val.take i.val)).take E.val).drop 4)
    (hz : ∀ x ∈ (flat (word.val.take i.val)).drop E.val, x = 0#u8) :
    rules.copy_payload_loop (MB hi ci) model word k w E data i ⦃ o =>
      copied (flat (word.val.take k.val)) E.val o ⦄ := by
  have hp : rules.PREFIX.val = 4 := by simp [rules.PREFIX]
  have hiw : i.val * w.val ≤ k.val * w.val := Nat.mul_le_mul_right _ hik
  unfold rules.copy_payload_loop
  step*
  rw [← clamp, ← clamp]
  simp only [rules.zero_from]
  have hlk : k.val ≤ word.val.length := hk
  have hwi : ∀ x ∈ word.val.take i.val, x.length = w.val := by
    intro x hx
    have e : word.val.take i.val = (word.val.take k.val).take i.val := by
      rw [List.take_take, Nat.min_eq_left hik]
    rw [e] at hx
    exact hw x (List.mem_of_mem_take hx)
  have hA := flat_length _ _ hwi
  rw [List.length_take, Nat.min_eq_left (by omega)] at hA
  have hik' : i.val < k.val := by scalar_tac
  have htm : word.val[i.val]'(by omega) ∈ word.val.take k.val := by
    rw [List.mem_iff_getElem]; exact ⟨i.val, by simp; omega, by simp⟩
  have htw := hw _ htm
  simp only [alloc.vec.Vec.length] at htw
  have hsh : shard.val = (word.val[i.val]'(by omega)).val := by
    rw [shard_post, basic.deref_val, t_post]
  have htake : word.val.take (i.val + 1) = word.val.take i.val ++ [word.val[i.val]'(by omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
  have hst : start.val = (flat (word.val.take i.val)).length := by rw [hA, start_post]
  step*
  · show «from».val ≤ «to».val
    rw [from_post, to_post, hp]; omega
  · have hdl : data.val.length = min E.val (i.val * w.val) - 4 := by
      rw [hd, List.length_drop, List.length_take, hA]
    simp only [alloc.vec.Vec.length, Slice.length] at *
    rw [hdl, s_post1, from_post, to_post, hp, start_post]
    omega
  · rw [data1_post, hd, i1_post, htake, flat_append, flat_cons, flat_nil, List.append_nil,
      chunk_step _ _ E.val w.val htw hE4, s_post, ← hst, List.slice, from_post, to_post, hp, hsh]
  · rw [i1_post, htake, flat_append, flat_cons, flat_nil, List.append_nil,
      zero_step _ _ E.val w.val htw, ← hst, ← to_post, ← hsh]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hz x hx
    · exact (b_post.mp ‹b = true›) x hx
  · simp only [copied, not_forall]
    have hb : ¬ ∀ x ∈ shard.val.drop «to».val, x = 0#u8 := fun h => ‹¬b = true› (b_post.mpr h)
    simp only [not_forall] at hb
    obtain ⟨x, hx, hne⟩ := hb
    refine ⟨x, ?_, hne⟩
    have e : word.val.take k.val = word.val.take (i.val + 1) ++ (word.val.take k.val).drop (i.val + 1) := by
      have e1 : word.val.take (i.val + 1) = (word.val.take k.val).take (i.val + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [e1]; exact (List.take_append_drop _ _).symm
    rw [e, flat_append, htake, flat_append, flat_cons, flat_nil, List.append_nil, List.drop_append,
      zero_step _ _ E.val w.val htw, ← hst, ← to_post, ← hsh]
    exact List.mem_append_left _ (List.mem_append_right _ hx)
  · have hik2 : i.val = k.val := by scalar_tac
    simp only [copied]
    rw [← hik2]
    exact ⟨hd, hz⟩
termination_by k.val - i.val
decreasing_by scalar_decr_tac

theorem eq_byte_iff (a : Std.U8) (n : Nat) : a = byte n ↔ a.val = n % 256 := by
  constructor
  · rintro rfl; exact byte_val n
  · intro h; apply UScalar.eq_of_val_eq; rw [h, byte_val]

theorem be4_iff (a b c e : Std.U8) (n : Nat) (hn : n < 4294967296) :
    [a, b, c, e] = be4 n ↔ a.val * 16777216 + b.val * 65536 + c.val * 256 + e.val = n := by
  have ha : a.val < 256 := by have := a.hBounds; simpa using this
  have hb : b.val < 256 := by have := b.hBounds; simpa using this
  have hc : c.val < 256 := by have := c.hBounds; simpa using this
  have he : e.val < 256 := by have := e.hBounds; simpa using this
  simp only [be4, List.cons.injEq, eq_byte_iff, and_true]
  omega

theorem take4 (F : List Std.U8) (a b c e : Std.U8) (h0 : F[0]? = some a) (h1 : F[1]? = some b)
    (h2 : F[2]? = some c) (h3 : F[3]? = some e) : F.take 4 = [a, b, c, e] := by
  rcases F with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, rest⟩⟩⟩⟩ <;> simp_all

theorem layout_iff (F d : List Std.U8) (k w : Nat) (hF : F.length = k * w) (hd : 4 + d.length ≤ k * w) :
    F = layout d k w ↔ (F.take 4 = be4 d.length ∧ (F.take (4 + d.length)).drop 4 = d ∧
      ∀ x ∈ F.drop (4 + d.length), x = 0#u8) := by
  have hb : (be4 d.length).length = 4 := rfl
  constructor
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · simp [layout, List.take_append, hb]
    · simp [layout, List.take_append, hb]
    · intro x hx
      simp only [layout, List.append_assoc] at hx
      rw [List.drop_append, List.drop_of_length_le (by rw [hb]; omega), hb, List.nil_append,
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append] at hx
      exact (List.eq_of_mem_replicate (List.mem_of_mem_drop hx))
  · rintro ⟨h1, h2, h3⟩
    rw [← List.take_append_drop (4 + d.length) F, ← List.take_append_drop 4 (F.take (4 + d.length)),
      List.take_take, Nat.min_eq_left (by omega), h1, h2]
    simp only [layout, List.append_assoc]
    congr 2
    rw [List.eq_replicate_iff]
    exact ⟨by rw [List.length_drop]; omega, h3⟩

theorem cast_u32_usize (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have h1 : x.val < 4294967296 := by have := x.hBounds; simpa using this
  have h2 : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  omega

theorem err_spec {E : Type _} (Q : alloc.vec.Vec Std.U8 → Prop) (h : ∀ d, ¬ Q d) :
    (ok (core.result.Result.Err (rules.Error.Inconsistent : rules.Error E)) :
      Result (core.result.Result (alloc.vec.Vec Std.U8) (rules.Error E))) ⦃ r =>
      (r = .Err .Inconsistent ∨ ∃ d, r = .Ok d) ∧ ∀ d, r = .Ok d ↔ Q d ⦄ := by
  simp only [Std.WP.spec_ok]
  refine ⟨by simp, fun d => ⟨fun e => by simp at e, fun hq => absurd hq (h d)⟩⟩

/-- `extract_data` on the model accepts exactly the shards that hold the layout of a payload at its
canonical width, and returns that payload. -/
theorem extract_data_spec {H C T P : Type _} (hi : formal.model.Hash H)
    (ci : formal.model.Commitment C T P) (model : formal.model.Model H C)
    (word : Slice (alloc.vec.Vec Std.U8)) (k w : Std.Usize) (hk0 : 0 < k.val)
    (hk : k.val ≤ word.length) (fits : k.val * w.val < Usize.max) :
    rules.extract_data (MB hi ci) model word k w ⦃ r =>
      (r = .Err .Inconsistent ∨ ∃ d, r = .Ok d) ∧
      ∀ d : alloc.vec.Vec Std.U8, r = .Ok d ↔
        ((∀ x ∈ word.val.take k.val, x.length = w.val) ∧ d.length ≤ 4294967295 ∧
          canon d.length k.val = w.val ∧ 4 + d.length ≤ k.val * w.val ∧
          flat (word.val.take k.val) = layout d.val k.val w.val) ⦄ := by
  have hp : rules.PREFIX.val = 4 := by simp [rules.PREFIX]
  unfold rules.extract_data
  simp only [rules.widths_are, rules.copy_payload, core.option.Option.ok_or]
  have hlk : k.val ≤ word.val.length := hk
  have hWiff : (∀ (j : ℕ) (hj : j < word.length), 0 ≤ j → j < k.val → (word.val[j]'hj).length = w.val) ↔
      ∀ x ∈ word.val.take k.val, x.length = w.val := by
    constructor
    · intro h x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_take]
      simp only [List.length_take] at hj
      exact h j (by simp [Slice.length]; omega) (Nat.zero_le _) (by omega)
    · intro h j hj _ hjk
      apply h
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp; omega, by simp⟩
  step
  split
  · have hW : ∀ x ∈ word.val.take k.val, x.length = w.val := hWiff.mp (b_post.mp ‹_›)
    have hFlen : (flat (word.val.take k.val)).length = k.val * w.val := by
      rw [flat_length _ _ hW, List.length_take, Nat.min_eq_left hlk]
    step*
    all_goals try (
      have h4 := take4 _ _ _ _ _ i_post i1_post i2_post i3_post
      have hL : data_len.val = i.val * 16777216 + i1.val * 65536 + i2.val * 256 + i3.val := by
        rw [data_len_post, cast_u32_usize]
        show i4.bv.toNat = _
        rw [i4_post, BitVec.toNat_cast]
        exact from_be_bytes_val i i1 i2 i3
      have hLt : data_len.val < 4294967296 := by
        have := i.hBounds; have := i1.hBounds; have := i2.hBounds; have := i3.hBounds
        simp at *; omega
      have hlenQ : ∀ d : alloc.vec.Vec Std.U8, (d.length ≤ 4294967295 ∧ 4 + d.length ≤ k.val * w.val ∧
          flat (word.val.take k.val) = layout d.val k.val w.val) → d.length = data_len.val := by
        rintro d ⟨hd1, hd2, hd3⟩
        have := ((layout_iff _ _ _ _ hFlen hd2).mp hd3).1
        rw [h4, be4_iff _ _ _ _ _ (by simp only [alloc.vec.Vec.length] at hd1; omega)] at this
        simp only [alloc.vec.Vec.length]; omega)
    · refine ⟨Or.inl trivial, fun d => ⟨fun e => by simp at e, fun hq => ?_⟩⟩
      obtain ⟨-, hd1, -, hd2, hd3⟩ := hq
      have := hlenQ d ⟨hd1, hd2, hd3⟩
      simp only [alloc.vec.Vec.length] at this hd2
      scalar_tac
    · have hle : data_len.val + 4 ≤ k.val * w.val := by scalar_tac
      step with canonical_shard_len_spec data_len k hk0 (by omega)
      split
      · apply err_spec
        rintro d ⟨-, hd1, hd2, hd3, hd4⟩
        have := hlenQ d ⟨hd1, hd3, hd4⟩
        rw [this, ← i6_post] at hd2
        have e : i6 = w := UScalar.eq_of_val_eq hd2
        have h := ‹(i6 != w) = true›
        simp [e] at h
      · step*
        · unfold alloc.vec.Vec.with_capacity; simp [flat]
        · intro x hx; simp [flat] at hx
        all_goals (
          have hE : i7.val = 4 + data_len.val := by scalar_tac
          have hiw : i6.val = w.val := by
            have h := ‹¬(i6 != w) = true›
            simpa using h)
        · rw [‹o = some value›] at o_post
          simp only [copied] at o_post
          obtain ⟨hdv, hz⟩ := o_post
          have hdl : value.length = data_len.val := by
            simp only [alloc.vec.Vec.length]
            rw [hdv, List.length_drop, List.length_take, hFlen]; omega
          have hQ : (∀ x ∈ word.val.take k.val, x.length = w.val) ∧ value.length ≤ 4294967295 ∧
              canon value.length k.val = w.val ∧ 4 + value.length ≤ k.val * w.val ∧
              flat (word.val.take k.val) = layout value.val k.val w.val := by
            refine ⟨hW, by omega, by rw [hdl, ← i6_post, hiw], by omega, ?_⟩
            have hdl' : value.val.length = data_len.val := hdl
            rw [layout_iff _ _ _ _ hFlen (by omega), h4, hdl', be4_iff _ _ _ _ _ hLt, ← hE]
            exact ⟨hL.symm, hdv.symm, hz⟩
          refine ⟨Or.inr ⟨value, rfl⟩, fun d => ⟨fun e => ?_, fun hq => ?_⟩⟩
          · simp only [core.result.Result.Ok.injEq] at e
            subst e; exact hQ
          · obtain ⟨-, hd1, -, hd3, hd4⟩ := hq
            have hlen := hlenQ d ⟨hd1, hd3, hd4⟩
            have hv := ((layout_iff _ _ _ _ hFlen hd3).mp hd4).2.1
            have hlen' : d.val.length = data_len.val := hlen
            rw [hlen', ← hE, ← hdv] at hv
            rw [alloc.vec.Vec.ext value d hv]
        · refine ⟨by simp, fun d => ⟨fun e => by simp at e, fun hq => ?_⟩⟩
          obtain ⟨-, hd1, -, hd3, hd4⟩ := hq
          have hlen := hlenQ d ⟨hd1, hd3, hd4⟩
          have hz := ((layout_iff _ _ _ _ hFlen hd3).mp hd4).2.2
          rw [‹o = none›] at o_post
          simp only [copied] at o_post
          exfalso; apply o_post
          rw [hE, ← hlen]
          exact hz
  · apply err_spec
    rintro d ⟨hd, -⟩
    exact ‹¬b = true› (b_post.mpr (hWiff.mpr hd))

end commonware_verification_coding.formal.layout
