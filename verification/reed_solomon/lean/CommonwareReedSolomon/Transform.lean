module
public import CommonwareReedSolomon.Novel
public import CommonwareReedSolomon.Skew

/-! # The transforms evaluate and interpolate in the novel basis

Production's schedules of the `Scalar` engine's FFT and IFFT (`engine/transform.rs`), run on
shards of one field element each (`formal/environment/model/elements.rs`), evaluate a polynomial given by its
coefficients in the novel basis and interpolate one from its values. `fft.spec` and `ifft.spec`
are the statements for later layers. Checked; nothing here is trusted. -/

namespace commonware_verification_reed_solomon.transform
open Aeneas Aeneas.Std CommonwareVerification
open commonware_verification_reed_solomon.bits commonware_verification_reed_solomon.reference
open commonware_verification_reed_solomon.tables commonware_verification_reed_solomon.field
open commonware_verification_reed_solomon.algebra commonware_verification_reed_solomon.scalar
open commonware_verification_reed_solomon.skew commonware_verification_reed_solomon.gf
open commonware_verification_reed_solomon.novel
open formal.environment.model.elements.Elements.Insts
@[expose] public section
noncomputable section

/-! ## One layer on one block -/

/-- An FFT layer on a block of `2^(m+1)` coefficients gives the coefficients of its halves. -/
theorem fft_layer_block (c c' : Nat → GF) (m base : Nat) (hm : m < 16)
    (hb : 2 ^ (m + 1) ∣ base)
    (h : ∀ j < 2 ^ m, c' j = c j + w (base >>> m) * c (j + 2 ^ m) ∧
      c' (j + 2 ^ m) = c (j + 2 ^ m) + c' j)
    (t : Nat) (ht : t < 2 ^ m) :
    novEval c' (2 ^ m) (base + t) = novEval c (2 ^ (m + 1)) (base + t) ∧
      novEval (fun j => c' (j + 2 ^ m)) (2 ^ m) (base + 2 ^ m + t) =
        novEval c (2 ^ (m + 1)) (base + 2 ^ m + t) := by
  constructor
  · rw [novEval_butterfly_lower c m base t hm hb ht]
    exact novEval_congr _ _ _ _ (fun j hj => (h j hj).1)
  · rw [novEval_butterfly_upper c m base t hm hb ht]
    apply novEval_congr
    intro j hj
    obtain ⟨h1, h2⟩ := h j hj
    show c' (j + 2 ^ m) = _
    rw [h2, h1]
    ring

/-- An IFFT layer joins the coefficients of two halves into those of the block. -/
theorem ifft_layer_block (a a' : Nat → GF) (m base : Nat) (hm : m < 16)
    (hb : 2 ^ (m + 1) ∣ base)
    (h : ∀ j < 2 ^ m, a' (j + 2 ^ m) = a (j + 2 ^ m) + a j ∧
      a' j = a j + w (base >>> m) * a' (j + 2 ^ m))
    (t : Nat) (ht : t < 2 ^ m) :
    novEval a' (2 ^ (m + 1)) (base + t) = novEval a (2 ^ m) (base + t) ∧
      novEval a' (2 ^ (m + 1)) (base + 2 ^ m + t) =
        novEval (fun j => a (j + 2 ^ m)) (2 ^ m) (base + 2 ^ m + t) := by
  constructor
  · rw [novEval_butterfly_lower a' m base t hm hb ht]
    apply novEval_congr
    intro j hj
    show a' j + _ = _
    rw [(h j hj).2, add_assoc, add_self, add_zero]
  · rw [novEval_butterfly_upper a' m base t hm hb ht]
    apply novEval_congr
    intro j hj
    obtain ⟨h1, h2⟩ := h j hj
    show a' j + _ = a (j + 2 ^ m)
    rw [h2]
    generalize a' (j + 2 ^ m) = H at h1 ⊢
    generalize w (base >>> m) = s
    have e : a j + s * H + (s + 1) * H = a j + H + (s * H + s * H) := by ring
    rw [e, add_self, add_zero, h1]
    have e2 : a j + (a (j + 2 ^ m) + a j) = a (j + 2 ^ m) + (a j + a j) := by ring
    rw [e2, add_self, add_zero]

/-! ## Shards of one element -/

/-- The element model of an array of shards. -/
abbrev Elements := formal.environment.model.elements.Elements

/-- The butterflies of the element model. -/
abbrev BInst :=
  Commonware_verification_reed_solomonEngineTransformButterflies

/-- The two-layer butterflies of the element model. -/
abbrev QInst :=
  Commonware_verification_reed_solomonEngineTransformQuads

/-- The range operations of the element model. -/
abbrev XInst :=
  Commonware_verification_reed_solomonEngineTransformShardXor

/-- Element `i` of a vector, as a field element. -/
def gv (v : alloc.vec.Vec Std.U16) (i : Nat) : GF := w (v.val[i]!).val

/-- Shard `i`, as a field element. -/
def g (e : Elements) (i : Nat) : GF := gv e.data i

theorem gv_index (v : alloc.vec.Vec Std.U16) (i : Nat) (h : i < v.val.length) :
    w (v.val[i]).val = gv v i := by
  simp [gv, List.getElem?_eq_getElem h]

theorem gv_set_eq (v : alloc.vec.Vec Std.U16) (i : Std.Usize) (x : Std.U16)
    (hi : i.val < v.val.length) : gv (v.set i x) i.val = w x.val := by
  simp [gv, hi]

theorem gv_set_ne (v : alloc.vec.Vec Std.U16) (i : Std.Usize) (x : Std.U16) (k : Nat)
    (h : k ≠ i.val) : gv (v.set i x) k = gv v k := by
  simp [gv, h]

theorem gv_val (v : alloc.vec.Vec Std.U16) (i : Nat) : (gv v i).val = (v.val[i]!).val := by
  unfold gv
  exact w_val _ (by scalar_tac)

theorem w_xor_u16 (a b : Std.U16) : w (a ^^^ b).val = w a.val + w b.val := by
  rw [UScalar.val_xor, w_xor]

/-- The element with logarithm `l`. -/
def gx (l : Nat) : GF := ⟨gexp l, gexp_lt l⟩

/-- The coefficient that a skew entry encodes: `GF_MODULUS` stands for zero. -/
def coef (l : Nat) : GF := if l = 65535 then 0 else gx l

/-- The tables and the number of shards are unchanged. -/
def Same (e r : Elements) : Prop :=
  r.data.val.length = e.data.val.length ∧ r.exp = e.exp ∧ r.log = e.log

theorem Same.refl (e : Elements) : Same e e := ⟨rfl, rfl, rfl⟩

theorem Same.trans {a b c : Elements} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- The FFT butterfly with coefficient `s`: `x += s * y`, then `y += x`. -/
def Bfly (s : GF) (x y : Nat) (e r : Elements) : Prop :=
  Same e r ∧ g r x = g e x + s * g e y ∧ g r y = g e y + g r x ∧
    ∀ k, k ≠ x → k ≠ y → g r k = g e k

/-- The IFFT butterfly with coefficient `s`: `y += x`, then `x += s * y`. -/
def IBfly (s : GF) (x y : Nat) (e r : Elements) : Prop :=
  Same e r ∧ g r y = g e y + g e x ∧ g r x = g e x + s * g r y ∧
    ∀ k, k ≠ x → k ≠ y → g r k = g e k

theorem xor.spec (e : Elements) (x y : Std.Usize) (hx : x.val < e.data.val.length)
    (hy : y.val < e.data.val.length) :
    BInst.xor e x y ⦃ r => Same e r ∧ g r x.val = g e x.val + g e y.val ∧
      ∀ k, k ≠ x.val → g r k = g e k ⦄ := by
  show Commonware_verification_reed_solomonEngineTransformButterflies.xor
    e x y ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonEngineTransformButterflies.xor
  step*
  refine ⟨⟨?_, rfl, rfl⟩, ?_, ?_⟩
  · simp [index_mut_back_post]
  · show gv _ _ = gv _ _ + gv _ _
    have e1 : i1 = i ^^^ value := UScalar.eq_of_val_eq i1_post
    rw [index_mut_back_post, gv_set_eq _ _ _ hx, e1, w_xor_u16, i_post, value_post,
      gv_index _ _ hx, gv_index _ _ hy]
  · intro k hk
    show gv _ _ = gv _ _
    rw [index_mut_back_post, gv_set_ne _ _ _ _ (hk)]

theorem w_mul (p a : Std.U16) (l : Nat) (h : p.val = gmul a.val (gexp l)) :
    w p.val = gx l * w a.val := by
  apply GF.ext
  rw [w_val _ (by scalar_tac), h, GF.val_mul, w_val _ (by scalar_tac), gmul_comm]
  rfl

theorem fft_butterfly.spec (e : Elements) (x y : Std.Usize) (l : Std.U16)
    (ht : TableSpec e.exp e.log) (hx : x.val < e.data.val.length)
    (hy : y.val < e.data.val.length) (hxy : x.val ≠ y.val) :
    BInst.fft_butterfly e x y l ⦃ r => Bfly (gx l.val) x.val y.val e r ⦄ := by
  show Commonware_verification_reed_solomonEngineTransformButterflies.fft_butterfly
    e x y l ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonEngineTransformButterflies.fft_butterfly
  step as ⟨i, hi⟩
  step with mul.gspec i l e.exp e.log ht as ⟨product, hp⟩
  step as ⟨i1, back, hi1, hback⟩
  subst hback
  step as ⟨i2, hi2, _⟩
  have hlen1 : (e.data.set x i2).val.length = e.data.val.length := by simp
  step as ⟨sum, hsum⟩
  step as ⟨i3, back1, hi3, hback1⟩
  subst hback1
  step as ⟨i4, hi4, _⟩
  have e2 : i2 = i1 ^^^ product := UScalar.eq_of_val_eq hi2
  have e4 : i4 = i3 ^^^ sum := UScalar.eq_of_val_eq hi4
  have hgx : gv (e.data.set x i2) x.val = g e x.val + gx l.val * g e y.val := by
    rw [gv_set_eq _ _ _ hx, e2, w_xor_u16, hi1,
      gv_index _ _ hx, w_mul product i l.val hp, hi, gv_index _ _ hy]
    rfl
  have hx' : x.val < (e.data.set x i2).val.length := by rw [hlen1]; exact hx
  have hy' : y.val < (e.data.set x i2).val.length := by rw [hlen1]; exact hy
  refine ⟨⟨?_, rfl, rfl⟩, ?_, ?_, ?_⟩
  · simp
  · show gv _ _ = _
    rw [gv_set_ne _ _ _ _ (hxy), hgx]
  · show gv _ _ = _ + gv _ _
    rw [gv_set_eq _ _ _ hy', e4, w_xor_u16, hi3, hsum,
      gv_index _ _ hy', gv_index _ _ hx',
      gv_set_ne _ _ _ _ (hxy),
      gv_set_ne e.data _ _ y.val (Ne.symm hxy)]
    rfl
  · intro k hkx hky
    show gv _ _ = gv _ _
    rw [gv_set_ne _ _ _ _ (hky),
      gv_set_ne _ _ _ _ (hkx)]

theorem ifft_butterfly.spec (e : Elements) (x y : Std.Usize) (l : Std.U16)
    (ht : TableSpec e.exp e.log) (hx : x.val < e.data.val.length)
    (hy : y.val < e.data.val.length) (hxy : x.val ≠ y.val) :
    BInst.ifft_butterfly e x y l ⦃ r => IBfly (gx l.val) x.val y.val e r ⦄ := by
  show Commonware_verification_reed_solomonEngineTransformButterflies.ifft_butterfly
    e x y l ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonEngineTransformButterflies.ifft_butterfly
  step as ⟨value, hvalue⟩
  step as ⟨i, back, hi, hback⟩
  subst hback
  step as ⟨i1, hi1, _⟩
  have hlen1 : (e.data.set y i1).val.length = e.data.val.length := by simp
  have hx' : x.val < (e.data.set y i1).val.length := by rw [hlen1]; exact hx
  have hy' : y.val < (e.data.set y i1).val.length := by rw [hlen1]; exact hy
  step as ⟨i2, hi2⟩
  step with mul.gspec i2 l e.exp e.log ht as ⟨product, hp⟩
  step as ⟨i3, back1, hi3, hback1⟩
  subst hback1
  step as ⟨i4, hi4, _⟩
  have e1 : i1 = i ^^^ value := UScalar.eq_of_val_eq hi1
  have e4 : i4 = i3 ^^^ product := UScalar.eq_of_val_eq hi4
  have hgy : gv (e.data.set y i1) y.val = g e y.val + g e x.val := by
    rw [gv_set_eq _ _ _ hy, e1, w_xor_u16, hi, hvalue,
      gv_index _ _ hx, gv_index _ _ hy]
    rfl
  have hgy2 : gv ((e.data.set y i1).set x i4) y.val = gv (e.data.set y i1) y.val := by
    rw [gv_set_ne _ _ _ _ (Ne.symm hxy)]
  refine ⟨⟨?_, rfl, rfl⟩, ?_, ?_, ?_⟩
  · simp
  · show gv _ _ = _
    rw [hgy2, hgy]
  · show gv _ _ = _ + _ * gv _ _
    rw [hgy2, gv_set_eq _ _ _ hx', e4, w_xor_u16, hi3,
      gv_index _ _ hx', w_mul product i2 l.val hp, hi2, gv_index _ _ hy',
      gv_set_ne e.data _ _ x.val (hxy)]
    rfl
  · intro k hkx hky
    show gv _ _ = gv _ _
    rw [gv_set_ne _ _ _ _ (hkx),
      gv_set_ne _ _ _ _ (hky)]

theorem coef_modulus : coef 65535 = 0 := by simp [coef]

theorem coef_ne (l : Nat) (h : l ≠ 65535) : coef l = gx l := by simp [coef, h]

/-- An FFT butterfly of the schedule: an XOR when the coefficient is zero. -/
def fbf (e : Elements) (x y : Std.Usize) (l : Std.U16) : RustM Elements :=
  if l = engine.field.GF_MODULUS then BInst.xor e y x else BInst.fft_butterfly e x y l

/-- An IFFT butterfly of the schedule: an XOR when the coefficient is zero. -/
def ibf (e : Elements) (x y : Std.Usize) (l : Std.U16) : RustM Elements :=
  if l = engine.field.GF_MODULUS then BInst.xor e y x else BInst.ifft_butterfly e x y l

theorem u16_modulus (l : Std.U16) : l = 65535#u16 ↔ l.val = 65535 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact UScalar.eq_of_val_eq h

theorem fbf.spec (e : Elements) (x y : Std.Usize) (l : Std.U16)
    (ht : TableSpec e.exp e.log) (hxy : x.val < y.val) (hy : y.val < e.data.val.length) :
    fbf e x y l ⦃ r => Bfly (coef l.val) x.val y.val e r ⦄ := by
  unfold fbf
  simp only [engine.field.GF_MODULUS]
  split
  · have hl : l.val = 65535 := (u16_modulus l).mp (by assumption)
    step with xor.spec e y x hy (by omega) as ⟨r, hs, h1, h2⟩
    refine ⟨hs, ?_, ?_, ?_⟩
    · rw [hl, coef_modulus, zero_mul, add_zero]
      exact h2 _ (by omega)
    · rw [h1, h2 x.val (by omega)]
    · intro k _ hky
      exact h2 k hky
  · have hl : l.val ≠ 65535 := fun h => by
      have : ¬ l = 65535#u16 := by assumption
      exact this ((u16_modulus l).mpr h)
    step with fft_butterfly.spec e x y l ht (by omega) hy (by omega) as ⟨r, hr⟩
    rw [coef_ne _ hl]
    exact hr

theorem ibf.spec (e : Elements) (x y : Std.Usize) (l : Std.U16)
    (ht : TableSpec e.exp e.log) (hxy : x.val < y.val) (hy : y.val < e.data.val.length) :
    ibf e x y l ⦃ r => IBfly (coef l.val) x.val y.val e r ⦄ := by
  unfold ibf
  simp only [engine.field.GF_MODULUS]
  split
  · have hl : l.val = 65535 := (u16_modulus l).mp (by assumption)
    step with xor.spec e y x hy (by omega) as ⟨r, hs, h1, h2⟩
    refine ⟨hs, h1, ?_, ?_⟩
    · rw [hl, coef_modulus, zero_mul, add_zero]
      exact h2 _ (by omega)
    · intro k _ hky
      exact h2 k hky
  · have hl : l.val ≠ 65535 := fun h => by
      have : ¬ l = 65535#u16 := by assumption
      exact this ((u16_modulus l).mpr h)
    step with ifft_butterfly.spec e x y l ht (by omega) hy (by omega) as ⟨r, hr⟩
    rw [coef_ne _ hl]
    exact hr

/-! ## Two layers on four shards -/

/-- The values of two FFT layers on the shards `p`, `p + d`, `p + 2 * d` and `p + 3 * d`: the
layer at distance `2 * d` with coefficient `s02`, then the layer at distance `d` with
coefficients `s01` and `s23`. -/
def FQuadVals (s01 s23 s02 : GF) (p d : Nat) (e r : Elements) : Prop :=
  g r p = (g e p + s02 * g e (p + 2 * d)) + s01 * (g e (p + d) + s02 * g e (p + 3 * d)) ∧
  g r (p + d) = (g e (p + d) + s02 * g e (p + 3 * d)) + g r p ∧
  g r (p + 2 * d) = (g e (p + 2 * d) + (g e p + s02 * g e (p + 2 * d))) +
    s23 * (g e (p + 3 * d) + (g e (p + d) + s02 * g e (p + 3 * d))) ∧
  g r (p + 3 * d) = (g e (p + 3 * d) + (g e (p + d) + s02 * g e (p + 3 * d))) + g r (p + 2 * d)

/-- The values of two IFFT layers: the layer at distance `d` with coefficients `s01` and
`s23`, then the layer at distance `2 * d` with coefficient `s02`. -/
def IQuadVals (s01 s23 s02 : GF) (p d : Nat) (e r : Elements) : Prop :=
  g r (p + 3 * d) = (g e (p + 3 * d) + g e (p + 2 * d)) + (g e (p + d) + g e p) ∧
  g r (p + d) = (g e (p + d) + g e p) + s02 * g r (p + 3 * d) ∧
  g r (p + 2 * d) = (g e (p + 2 * d) + s23 * (g e (p + 3 * d) + g e (p + 2 * d))) +
    (g e p + s01 * (g e (p + d) + g e p)) ∧
  g r p = (g e p + s01 * (g e (p + d) + g e p)) + s02 * g r (p + 2 * d)

/-- Shards other than the four of a quad are unchanged. -/
def QuadFrame (p d : Nat) (e r : Elements) : Prop :=
  ∀ k, k ≠ p → k ≠ p + d → k ≠ p + 2 * d → k ≠ p + 3 * d → g r k = g e k

theorem fquad_of_bfly (s01 s23 s02 : GF) (p d : Nat) (hd : 0 < d) (e e1 e2 e3 e4 : Elements)
    (h1 : Bfly s02 p (p + 2 * d) e e1) (h2 : Bfly s02 (p + d) (p + 3 * d) e1 e2)
    (h3 : Bfly s01 p (p + d) e2 e3) (h4 : Bfly s23 (p + 2 * d) (p + 3 * d) e3 e4) :
    Same e e4 ∧ FQuadVals s01 s23 s02 p d e e4 ∧ QuadFrame p d e e4 := by
  obtain ⟨a1, b1, c1, f1⟩ := h1
  obtain ⟨a2, b2, c2, f2⟩ := h2
  obtain ⟨a3, b3, c3, f3⟩ := h3
  obtain ⟨a4, b4, c4, f4⟩ := h4
  have x0 : g e4 p = g e3 p := f4 _ (by omega) (by omega)
  have x1 : g e4 (p + d) = g e3 (p + d) := f4 _ (by omega) (by omega)
  have y2 : g e3 (p + 2 * d) = g e2 (p + 2 * d) := f3 _ (by omega) (by omega)
  have y3 : g e3 (p + 3 * d) = g e2 (p + 3 * d) := f3 _ (by omega) (by omega)
  have z0 : g e2 p = g e1 p := f2 _ (by omega) (by omega)
  have z2 : g e2 (p + 2 * d) = g e1 (p + 2 * d) := f2 _ (by omega) (by omega)
  have u1 : g e1 (p + d) = g e (p + d) := f1 _ (by omega) (by omega)
  have u3 : g e1 (p + 3 * d) = g e (p + 3 * d) := f1 _ (by omega) (by omega)
  refine ⟨(a1.trans a2).trans (a3.trans a4), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [x0, b3, z0, b1, b2, u1, u3]
  · rw [x1, x0, c3, b2, u1, u3]
  · rw [b4, y2, y3, z2, c1, c2, b1, b2, u1, u3]
  · rw [c4, y3, c2, b2, u1, u3]
  · intro k k0 k1 k2 k3
    rw [f4 k k2 k3, f3 k k0 k1, f2 k k1 k3, f1 k k0 k2]

theorem iquad_of_ibfly (s01 s23 s02 : GF) (p d : Nat) (hd : 0 < d) (e e1 e2 e3 e4 : Elements)
    (h1 : IBfly s01 p (p + d) e e1) (h2 : IBfly s23 (p + 2 * d) (p + 3 * d) e1 e2)
    (h3 : IBfly s02 p (p + 2 * d) e2 e3) (h4 : IBfly s02 (p + d) (p + 3 * d) e3 e4) :
    Same e e4 ∧ IQuadVals s01 s23 s02 p d e e4 ∧ QuadFrame p d e e4 := by
  obtain ⟨a1, b1, c1, f1⟩ := h1
  obtain ⟨a2, b2, c2, f2⟩ := h2
  obtain ⟨a3, b3, c3, f3⟩ := h3
  obtain ⟨a4, b4, c4, f4⟩ := h4
  have x0 : g e4 p = g e3 p := f4 _ (by omega) (by omega)
  have x2 : g e4 (p + 2 * d) = g e3 (p + 2 * d) := f4 _ (by omega) (by omega)
  have y1 : g e3 (p + d) = g e2 (p + d) := f3 _ (by omega) (by omega)
  have y3 : g e3 (p + 3 * d) = g e2 (p + 3 * d) := f3 _ (by omega) (by omega)
  have z0 : g e2 p = g e1 p := f2 _ (by omega) (by omega)
  have z1 : g e2 (p + d) = g e1 (p + d) := f2 _ (by omega) (by omega)
  have u2 : g e1 (p + 2 * d) = g e (p + 2 * d) := f1 _ (by omega) (by omega)
  have u3 : g e1 (p + 3 * d) = g e (p + 3 * d) := f1 _ (by omega) (by omega)
  have v3 : g e2 (p + 3 * d) = g e (p + 3 * d) + g e (p + 2 * d) := by rw [b2, u3, u2]
  have v1 : g e1 (p + d) = g e (p + d) + g e p := b1
  refine ⟨(a1.trans a2).trans (a3.trans a4), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [b4, y3, v3, y1, z1, v1]
  · rw [c4, y1, z1, v1]
  · rw [x2, b3, c2, v3, u2, z0, c1, v1]
  · rw [x0, x2, c3, z0, c1, v1]
  · intro k k0 k1 k2 k3
    rw [f4 k k1 k3, f3 k k0 k2, f2 k k2 k3, f1 k k0 k1]

theorem fft_two_layers_eq (e : Elements) (pos dist : Std.Usize) (l01 l23 l02 : Std.U16) :
    engine.transform.fft_two_layers BInst e pos dist l01 l23 l02 = (do
      let s1 ← pos + dist
      let s2 ← s1 + dist
      let s3 ← s2 + dist
      let e1 ← fbf e pos s2 l02
      let e2 ← fbf e1 s1 s3 l02
      let e3 ← fbf e2 pos s1 l01
      fbf e3 s2 s3 l23) := by
  unfold engine.transform.fft_two_layers fbf
  by_cases h : l02 = engine.field.GF_MODULUS <;> simp only [h, ↓reduceIte, Std.bind_assoc]

theorem ifft_two_layers_eq (e : Elements) (pos dist : Std.Usize) (l01 l23 l02 : Std.U16) :
    engine.transform.ifft_two_layers BInst e pos dist l01 l23 l02 = (do
      let s1 ← pos + dist
      let s2 ← s1 + dist
      let s3 ← s2 + dist
      let e1 ← ibf e pos s1 l01
      let e2 ← ibf e1 s2 s3 l23
      let e3 ← ibf e2 pos s2 l02
      ibf e3 s1 s3 l02) := by
  unfold engine.transform.ifft_two_layers ibf
  by_cases h : l02 = engine.field.GF_MODULUS <;> simp only [h, ↓reduceIte]

theorem Same.tables {e r : Elements} (h : Same e r) (ht : TableSpec e.exp e.log) :
    TableSpec r.exp r.log := by
  rw [h.2.1, h.2.2]
  exact ht

theorem fft_quad.spec (e : Elements) (pos dist : Std.Usize) (l01 l23 l02 : Std.U16)
    (ht : TableSpec e.exp e.log) (hd : 0 < dist.val)
    (hb : pos.val + 3 * dist.val < e.data.val.length) :
    QInst.fft_quad e pos dist l01 l23 l02 ⦃ r => Same e r ∧
      FQuadVals (coef l01.val) (coef l23.val) (coef l02.val) pos.val dist.val e r ∧
      QuadFrame pos.val dist.val e r ⦄ := by
  show engine.transform.fft_two_layers BInst e pos dist l01 l23 l02 ⦃ _ ⦄
  rw [fft_two_layers_eq]
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, hs3⟩
  step with fbf.spec e pos s2 l02 ht (by omega) (by omega) as ⟨e1, h1⟩
  step with fbf.spec e1 s1 s3 l02 (h1.1.tables ht) (by omega) (by rw [h1.1.1]; omega)
    as ⟨e2, h2⟩
  have a2 := h1.1.trans h2.1
  step with fbf.spec e2 pos s1 l01 (a2.tables ht) (by omega) (by rw [a2.1]; omega) as ⟨e3, h3⟩
  have a3 := a2.trans h3.1
  step with fbf.spec e3 s2 s3 l23 (a3.tables ht) (by omega) (by rw [a3.1]; omega) as ⟨e4, h4⟩
  have p1 : s1.val = pos.val + dist.val := hs1
  have p2 : s2.val = pos.val + 2 * dist.val := by omega
  have p3 : s3.val = pos.val + 3 * dist.val := by omega
  rw [p2] at h1
  rw [p1, p3] at h2
  rw [p1] at h3
  rw [p2, p3] at h4
  exact fquad_of_bfly _ _ _ _ _ hd e e1 e2 e3 e4 h1 h2 h3 h4

theorem ifft_quad.spec (e : Elements) (pos dist : Std.Usize) (l01 l23 l02 : Std.U16)
    (ht : TableSpec e.exp e.log) (hd : 0 < dist.val)
    (hb : pos.val + 3 * dist.val < e.data.val.length) :
    QInst.ifft_quad e pos dist l01 l23 l02 ⦃ r => Same e r ∧
      IQuadVals (coef l01.val) (coef l23.val) (coef l02.val) pos.val dist.val e r ∧
      QuadFrame pos.val dist.val e r ⦄ := by
  show engine.transform.ifft_two_layers BInst e pos dist l01 l23 l02 ⦃ _ ⦄
  rw [ifft_two_layers_eq]
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, hs3⟩
  step with ibf.spec e pos s1 l01 ht (by omega) (by omega) as ⟨e1, h1⟩
  step with ibf.spec e1 s2 s3 l23 (h1.1.tables ht) (by omega) (by rw [h1.1.1]; omega)
    as ⟨e2, h2⟩
  have a2 := h1.1.trans h2.1
  step with ibf.spec e2 pos s2 l02 (a2.tables ht) (by omega) (by rw [a2.1]; omega) as ⟨e3, h3⟩
  have a3 := a2.trans h3.1
  step with ibf.spec e3 s1 s3 l02 (a3.tables ht) (by omega) (by rw [a3.1]; omega) as ⟨e4, h4⟩
  have p1 : s1.val = pos.val + dist.val := hs1
  have p2 : s2.val = pos.val + 2 * dist.val := by omega
  have p3 : s3.val = pos.val + 3 * dist.val := by omega
  rw [p1] at h1
  rw [p2, p3] at h2
  rw [p2] at h3
  rw [p1, p3] at h4
  exact iquad_of_ibfly _ _ _ _ _ hd e e1 e2 e3 e4 h1 h2 h3 h4

/-- `k` is none of the four shards of the quad at `p`. -/
def QuadIdx (p d k : Nat) : Prop := k ≠ p ∧ k ≠ p + d ∧ k ≠ p + 2 * d ∧ k ≠ p + 3 * d

/-! ## The passes of the FFT -/

theorem fft_passes_loop0_loop0_loop0.spec (e : Elements) (pos dist r : Std.Usize)
    (l01 l02 l23 : Std.U16) (i : Std.Usize) (ht : TableSpec e.exp e.log) (hd : 0 < dist.val)
    (hri : r.val ≤ i.val) (hir : i.val ≤ r.val + dist.val)
    (hb : pos.val + r.val + 4 * dist.val ≤ e.data.val.length) :
    engine.transform.fft_passes_loop0_loop0_loop0 QInst e pos dist r l01 l02 l23 i ⦃ o =>
      Same e o ∧
      (∀ j, i.val ≤ j → j < r.val + dist.val →
        FQuadVals (coef l01.val) (coef l23.val) (coef l02.val) (pos.val + j) dist.val e o) ∧
      ∀ k, (∀ j, i.val ≤ j → j < r.val + dist.val → QuadIdx (pos.val + j) dist.val k) →
        g o k = g e k ⦄ := by
  unfold engine.transform.fft_passes_loop0_loop0_loop0
  step as ⟨i1, hi1⟩
  split
  · have hlt : i.val < r.val + dist.val := by scalar_tac
    step as ⟨i2, hi2⟩
    step with fft_quad.spec e i2 dist l01 l23 l02 ht hd (by omega) as ⟨e1, hs1, hv1, hf1⟩
    step as ⟨i3, hi3⟩
    step with fft_passes_loop0_loop0_loop0.spec e1 pos dist r l01 l02 l23 i3 (hs1.tables ht) hd
      (by omega) (by omega) (by rw [hs1.1]; omega) as ⟨o, hs, hv, hf⟩
    rw [hi2] at hv1 hf1
    refine ⟨hs1.trans hs, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hji : j = i.val
      · subst hji
        obtain ⟨q1, q2, q3, q4⟩ := hv1
        have f0 := hf (pos.val + i.val) (fun j _ _ => by unfold QuadIdx; omega)
        have f1 := hf (pos.val + i.val + dist.val) (fun j _ _ => by unfold QuadIdx; omega)
        have f2 := hf (pos.val + i.val + 2 * dist.val) (fun j _ _ => by unfold QuadIdx; omega)
        have f3 := hf (pos.val + i.val + 3 * dist.val) (fun j _ _ => by unfold QuadIdx; omega)
        unfold FQuadVals
        rw [f0, f1, f2, f3]
        exact ⟨q1, q2, q3, q4⟩
      · have hv' := hv j (by omega) hj2
        have f0 := hf1 (pos.val + j) (by omega) (by omega) (by omega) (by omega)
        have f1 := hf1 (pos.val + j + dist.val) (by omega) (by omega) (by omega) (by omega)
        have f2 := hf1 (pos.val + j + 2 * dist.val) (by omega) (by omega) (by omega) (by omega)
        have f3 := hf1 (pos.val + j + 3 * dist.val) (by omega) (by omega) (by omega) (by omega)
        unfold FQuadVals at hv' ⊢
        rw [f0, f1, f2, f3] at hv'
        exact hv'
    · intro k hk
      have h0 := hk i.val (Nat.le_refl _) hlt
      unfold QuadIdx at h0
      rw [hf k (fun j hj1 hj2 => hk j (by omega) hj2)]
      exact hf1 k h0.1 h0.2.1 h0.2.2.1 h0.2.2.2
  · step*
    exact ⟨Same.refl e, fun j hj1 hj2 => by scalar_tac, fun _ _ => trivial⟩
termination_by r.val + dist.val - i.val
decreasing_by scalar_decr_tac

theorem ifft_passes_loop0_loop0_loop0.spec (e : Elements) (pos dist r : Std.Usize)
    (l01 l02 l23 : Std.U16) (i : Std.Usize) (ht : TableSpec e.exp e.log) (hd : 0 < dist.val)
    (hri : r.val ≤ i.val) (hir : i.val ≤ r.val + dist.val)
    (hb : pos.val + r.val + 4 * dist.val ≤ e.data.val.length) :
    engine.transform.ifft_passes_loop0_loop0_loop0 QInst e pos dist r l01 l02 l23 i ⦃ o =>
      Same e o ∧
      (∀ j, i.val ≤ j → j < r.val + dist.val →
        IQuadVals (coef l01.val) (coef l23.val) (coef l02.val) (pos.val + j) dist.val e o) ∧
      ∀ k, (∀ j, i.val ≤ j → j < r.val + dist.val → QuadIdx (pos.val + j) dist.val k) →
        g o k = g e k ⦄ := by
  unfold engine.transform.ifft_passes_loop0_loop0_loop0
  step as ⟨i1, hi1⟩
  split
  · have hlt : i.val < r.val + dist.val := by scalar_tac
    step as ⟨i2, hi2⟩
    step with ifft_quad.spec e i2 dist l01 l23 l02 ht hd (by omega) as ⟨e1, hs1, hv1, hf1⟩
    step as ⟨i3, hi3⟩
    step with ifft_passes_loop0_loop0_loop0.spec e1 pos dist r l01 l02 l23 i3 (hs1.tables ht) hd
      (by omega) (by omega) (by rw [hs1.1]; omega) as ⟨o, hs, hv, hf⟩
    rw [hi2] at hv1 hf1
    refine ⟨hs1.trans hs, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hji : j = i.val
      · subst hji
        obtain ⟨q1, q2, q3, q4⟩ := hv1
        have f0 := hf (pos.val + i.val) (fun j _ _ => by unfold QuadIdx; omega)
        have f1 := hf (pos.val + i.val + dist.val) (fun j _ _ => by unfold QuadIdx; omega)
        have f2 := hf (pos.val + i.val + 2 * dist.val) (fun j _ _ => by unfold QuadIdx; omega)
        have f3 := hf (pos.val + i.val + 3 * dist.val) (fun j _ _ => by unfold QuadIdx; omega)
        unfold IQuadVals
        rw [f0, f1, f2, f3]
        exact ⟨q1, q2, q3, q4⟩
      · have hv' := hv j (by omega) hj2
        have f0 := hf1 (pos.val + j) (by omega) (by omega) (by omega) (by omega)
        have f1 := hf1 (pos.val + j + dist.val) (by omega) (by omega) (by omega) (by omega)
        have f2 := hf1 (pos.val + j + 2 * dist.val) (by omega) (by omega) (by omega) (by omega)
        have f3 := hf1 (pos.val + j + 3 * dist.val) (by omega) (by omega) (by omega) (by omega)
        unfold IQuadVals at hv' ⊢
        rw [f0, f1, f2, f3] at hv'
        exact hv'
    · intro k hk
      have h0 := hk i.val (Nat.le_refl _) hlt
      unfold QuadIdx at h0
      rw [hf k (fun j hj1 hj2 => hk j (by omega) hj2)]
      exact hf1 k h0.1 h0.2.1 h0.2.2.1 h0.2.2.2
  · step*
    exact ⟨Same.refl e, fun j hj1 hj2 => by scalar_tac, fun _ _ => trivial⟩
termination_by r.val + dist.val - i.val
decreasing_by scalar_decr_tac

/-! ## Blocks of coefficients -/

/-- The skew table holds the logarithms of the shifted block offsets. -/
def SkewSpec (log : Table) (s : SkewT) : Prop :=
  ∀ m ≤ 15, ∀ q < 2 ^ (15 - m), aget s (idx m q) = get log (2 * q)

/-- The coefficient of the layer at distance `2^m` for the block at offset `j`. -/
theorem skew_coef (exp log : Table) (s : SkewT) (ht : TableSpec exp log) (hs : SkewSpec log s)
    (m j : Nat) (hm : m ≤ 15) (hj : 2 ^ (m + 1) ∣ j) (hb : j + 2 ^ (m + 1) ≤ 65536) :
    coef (aget s (j + 2 ^ m - 1)) = w (j >>> m) := by
  obtain ⟨q, rfl⟩ := hj
  have hA : 0 < 2 ^ m := by positivity
  have hA1 : 0 < 2 ^ (m + 1) := by positivity
  have hq : q < 2 ^ (15 - m) := by
    by_contra hc
    have hle : 2 ^ (m + 1) * 2 ^ (15 - m) ≤ 2 ^ (m + 1) * q := Nat.mul_le_mul_left _ (by omega)
    rw [← pow_add, show m + 1 + (15 - m) = 16 by omega] at hle
    simp only [Nat.reducePow] at hle
    omega
  have e1 : 2 ^ (m + 1) * q = 2 * (2 ^ m * q) := by rw [pow_succ]; ring
  have hix : 2 ^ (m + 1) * q + 2 ^ m - 1 = idx m q := by
    unfold idx
    omega
  have hsh : (2 ^ (m + 1) * q) >>> m = 2 * q := by
    rw [Nat.shiftRight_eq_div_pow, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ hA]
  rw [hix, hs m hm q hq, hsh]
  by_cases h0 : q = 0
  · subst h0
    rw [Nat.mul_zero, ht.log_zero, coef_modulus]
    rfl
  · have h2 : 2 * q ≠ 0 := by omega
    have h2lt : 2 * q < 65536 := by
      have : 2 ^ (15 - m) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [Nat.reducePow] at this
      omega
    have hlt := ht.log_lt _ h2 h2lt
    rw [coef_ne _ (by omega)]
    apply GF.ext
    show gexp (get log (2 * q)) = (w (2 * q)).val
    rw [gexp_log exp log ht _ h2 h2lt, w_val _ h2lt]

/-- The shards from `p` on, as coefficients. -/
def blk (e : Elements) (p : Nat) : Nat → GF := fun j => g e (p + j)

/-- The `B` shards from `pos + r` on are coefficients of a polynomial whose value at the point
`delta + r + t` is `V (r + t)`, for `t < B`. -/
def Blk (V : Nat → GF) (delta pos B : Nat) (e : Elements) (r : Nat) : Prop :=
  ∀ t < B, novEval (blk e (pos + r)) B (delta + r + t) = V (r + t)

theorem Blk.congr {V : Nat → GF} {delta pos B : Nat} {e o : Elements} {r : Nat}
    (h : Blk V delta pos B e r) (hf : ∀ j < B, g o (pos + r + j) = g e (pos + r + j)) :
    Blk V delta pos B o r := by
  intro t ht
  rw [← h t ht]
  exact novEval_congr _ _ _ _ hf

theorem g_congr (e : Elements) {a b : Nat} (h : a = b) : g e a = g e b := by rw [h]

theorem sh1 (e : Elements) (s : GF) {i i' k k' : Nat} (hi : i = i') (hk : k = k') :
    g e i + s * g e k = g e i' + s * g e k' := by rw [hi, hk]

theorem sh2 (e : Elements) (s : GF) {i i' k k' l l' : Nat} (hi : i = i') (hk : k = k')
    (hl : l = l') : g e i + (g e k + s * g e l) = g e i' + (g e k' + s * g e l') := by
  rw [hi, hk, hl]

theorem dvd_step (D r n : Nat) (hr : D ∣ r) (hn : D ∣ n) (h : r < n) : r + D ≤ n := by
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hn
  have hD : 0 < D := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at h)
  have hab : a < b := Nat.lt_of_mul_lt_mul_left h
  calc D * a + D = D * (a + 1) := by ring
    _ ≤ D * b := Nat.mul_le_mul_left _ hab

/-- Two FFT layers turn the coefficients of a block of `4 * 2^m` into those of its quarters. -/
theorem fft_quad_block (V : Nat → GF) (delta pos : Nat) (e o : Elements) (m r : Nat)
    (hm : m + 2 ≤ 16) (hdiv : 2 ^ (m + 2) ∣ delta + r)
    (hq : ∀ j < 2 ^ m, FQuadVals (w ((delta + r) >>> m)) (w ((delta + r + 2 * 2 ^ m) >>> m))
      (w ((delta + r) >>> (m + 1))) (pos + r + j) (2 ^ m) e o)
    (hin : Blk V delta pos (4 * 2 ^ m) e r) :
    Blk V delta pos (2 ^ m) o r ∧ Blk V delta pos (2 ^ m) o (r + 2 ^ m) ∧
      Blk V delta pos (2 ^ m) o (r + 2 * 2 ^ m) ∧ Blk V delta pos (2 ^ m) o (r + 3 * 2 ^ m) := by
  have e2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have e4 : 2 ^ (m + 1 + 1) = 4 * 2 ^ m := by rw [pow_succ, pow_succ]; ring
  generalize hd : 2 ^ m = d at *
  have hdpos : 0 < d := by rw [← hd]; positivity
  generalize hs02 : w ((delta + r) >>> (m + 1)) = s02 at *
  generalize hs01 : w ((delta + r) >>> m) = s01 at *
  generalize hs23 : w ((delta + r + 2 * d) >>> m) = s23 at *
  have hdiv1 : 2 ^ (m + 1) ∣ delta + r := Dvd.dvd.trans (pow_dvd_pow 2 (by omega)) hdiv
  have hdiv3 : 2 ^ (m + 1) ∣ delta + r + 2 * d := by
    rw [← e2]
    exact Nat.dvd_add hdiv1 (dvd_refl _)
  let b : Nat → GF := fun u =>
    if u < 2 * d then g e (pos + r + u) + s02 * g e (pos + r + u + 2 * d)
    else g e (pos + r + u) + (g e (pos + r + u - 2 * d) + s02 * g e (pos + r + u))
  have hb_lo : ∀ u, u < 2 * d → b u = g e (pos + r + u) + s02 * g e (pos + r + u + 2 * d) :=
    fun u hu => by simp only [b, hu, ↓reduceIte]
  have hb_hi : ∀ u, ¬ u < 2 * d →
      b u = g e (pos + r + u) + (g e (pos + r + u - 2 * d) + s02 * g e (pos + r + u)) :=
    fun u hu => by simp only [b, hu, ↓reduceIte]
  have L1 := fft_layer_block (blk e (pos + r)) b (m + 1) (delta + r) (by omega) hdiv (by
    intro j hj
    rw [e2] at hj ⊢
    rw [hs02]
    constructor
    · rw [hb_lo j hj]
      exact sh1 e s02 rfl (by omega)
    · rw [hb_hi _ (by omega), hb_lo j hj]
      exact sh2 e s02 rfl (by omega) (by omega))
  have L2 := fft_layer_block b (blk o (pos + r)) m (delta + r) (by omega) hdiv1 (by
    intro j hj
    rw [hd] at hj ⊢
    rw [hs01]
    obtain ⟨q1, q2, q3, q4⟩ := hq j hj
    have B0 := hb_lo j (by omega)
    have B1 : b (j + d) = g e (pos + r + j + d) + s02 * g e (pos + r + j + 3 * d) := by
      rw [hb_lo _ (by omega)]
      exact sh1 e s02 (by omega) (by omega)
    constructor
    · show g o (pos + r + j) = _
      rw [B0, B1]
      exact q1
    · show g o (pos + r + (j + d)) = _ + g o (pos + r + j)
      rw [B1, g_congr o (show pos + r + (j + d) = pos + r + j + d by omega)]
      exact q2)
  have L3 := fft_layer_block (fun j => b (j + 2 ^ (m + 1))) (blk o (pos + (r + 2 * d))) m
    (delta + r + 2 * d) (by omega) hdiv3 (by
    intro j hj
    rw [hd] at hj ⊢
    rw [hs23, e2]
    obtain ⟨q1, q2, q3, q4⟩ := hq j hj
    have B2 : b (j + 2 * d) =
        g e (pos + r + j + 2 * d) + (g e (pos + r + j) + s02 * g e (pos + r + j + 2 * d)) := by
      rw [hb_hi _ (by omega)]
      exact sh2 e s02 (by omega) (by omega) (by omega)
    have B3 : b (j + d + 2 * d) =
        g e (pos + r + j + 3 * d) + (g e (pos + r + j + d) + s02 * g e (pos + r + j + 3 * d)) := by
      rw [hb_hi _ (by omega)]
      exact sh2 e s02 (by omega) (by omega) (by omega)
    constructor
    · show g o (pos + (r + 2 * d) + j) = b (j + 2 * d) + s23 * b (j + d + 2 * d)
      rw [B2, B3, g_congr o (show pos + (r + 2 * d) + j = pos + r + j + 2 * d by omega)]
      exact q3
    · show g o (pos + (r + 2 * d) + (j + d)) = b (j + d + 2 * d) + g o (pos + (r + 2 * d) + j)
      rw [B3, g_congr o (show pos + (r + 2 * d) + (j + d) = pos + r + j + 3 * d by omega),
        g_congr o (show pos + (r + 2 * d) + j = pos + r + j + 2 * d by omega)]
      exact q4)
  rw [hd] at L2 L3
  rw [e2] at L1 L2 L3
  rw [e4] at L1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [(L2 t ht).1, (L1 t (by omega)).1]
    exact hin t (by omega)
  · intro t ht
    have h2 := (L2 t ht).2
    have h1 := (L1 (d + t) (by omega)).1
    have h0 := hin (d + t) (by omega)
    rw [show delta + r + (d + t) = delta + r + d + t by omega] at h1 h0
    rw [show delta + (r + d) + t = delta + r + d + t by omega,
      show r + d + t = r + (d + t) by omega, ← h0, ← h1, ← h2]
    exact novEval_congr _ _ _ _ (fun j _ => g_congr o (by omega))
  · intro t ht
    have h2 := (L3 t ht).1
    have h1 := (L1 t (by omega)).2
    have h0 := hin (2 * d + t) (by omega)
    rw [show delta + r + (2 * d + t) = delta + r + 2 * d + t by omega] at h0
    rw [show delta + (r + 2 * d) + t = delta + r + 2 * d + t by omega,
      show r + 2 * d + t = r + (2 * d + t) by omega, ← h0, ← h1, ← h2]
  · intro t ht
    have h2 := (L3 t ht).2
    have h1 := (L1 (d + t) (by omega)).2
    have h0 := hin (3 * d + t) (by omega)
    rw [show delta + r + (3 * d + t) = delta + r + 2 * d + d + t by omega] at h0
    rw [show delta + r + 2 * d + (d + t) = delta + r + 2 * d + d + t by omega] at h1
    rw [show delta + (r + 3 * d) + t = delta + r + 2 * d + d + t by omega,
      show r + 3 * d + t = r + (3 * d + t) by omega, ← h0, ← h1, ← h2]
    exact novEval_congr _ _ _ _ (fun j _ => g_congr o (by omega))

/-! ## The FFT -/

theorem skew_index (s : SkewT) (i : Std.Usize) (l : Std.U16) (h : i.val < 65535)
    (hl : l = s.val[i.val]'(by simp; exact h)) : l.val = aget s i.val := by
  rw [hl]
  exact aget_index s i (by simp; exact h)

theorem fft_passes_loop0_loop0.spec (e : Elements) (skew : SkewT)
    (pos trunc delta dist4 dist r : Std.Usize) (V : Nat → GF) (n m : Nat)
    (ht : TableSpec e.exp e.log) (hs : SkewSpec e.log skew) (hm : m + 2 ≤ 16)
    (hd : dist.val = 2 ^ m) (hd4 : dist4.val = 4 * 2 ^ m) (hn : 4 * 2 ^ m ∣ n)
    (hdel : 4 * 2 ^ m ∣ delta.val) (hbound : delta.val + n ≤ 65536)
    (hlen : pos.val + n ≤ e.data.val.length) (htr : trunc.val ≤ n) (hr : 4 * 2 ^ m ∣ r.val)
    (hA : ∀ ρ, 2 ^ m ∣ ρ → ρ < r.val → ρ < trunc.val →
      Blk V delta.val pos.val (2 ^ m) e ρ)
    (hB : ∀ ρ, 4 * 2 ^ m ∣ ρ → r.val ≤ ρ → ρ < trunc.val →
      Blk V delta.val pos.val (4 * 2 ^ m) e ρ) :
    engine.transform.fft_passes_loop0_loop0 QInst e skew pos trunc delta dist4 dist r ⦃ o =>
      Same e o ∧
      (∀ ρ, 2 ^ m ∣ ρ → ρ < trunc.val → Blk V delta.val pos.val (2 ^ m) o ρ) ∧
      ∀ k, (k < pos.val + r.val ∨ pos.val + n ≤ k) → g o k = g e k ⦄ := by
  unfold engine.transform.fft_passes_loop0_loop0
  have e2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have e4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_succ, pow_succ]; ring
  have hdpos : 0 < 2 ^ m := by positivity
  split
  · have hlt : r.val < trunc.val := by scalar_tac
    have hfit : r.val + 4 * 2 ^ m ≤ n := dvd_step _ _ _ hr hn (by omega)
    have hdvd : 4 * 2 ^ m ∣ delta.val + r.val := Nat.dvd_add hdel hr
    have hdvd1 : 2 ^ (m + 1) ∣ delta.val + r.val :=
      Dvd.dvd.trans ⟨2, by rw [e2]; ring⟩ hdvd
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨base, hbase⟩
    step as ⟨l01, hl01⟩
    step as ⟨i2, hi2⟩
    step as ⟨l02, hl02⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨l23, hl23⟩
    have c01 : coef l01.val = w ((delta.val + r.val) >>> m) := by
      rw [skew_index skew base l01 (by omega) hl01,
        show base.val = delta.val + r.val + 2 ^ m - 1 by omega]
      exact skew_coef e.exp e.log skew ht hs m _ (by omega) hdvd1 (by omega)
    have c02 : coef l02.val = w ((delta.val + r.val) >>> (m + 1)) := by
      rw [skew_index skew i2 l02 (by omega) hl02,
        show i2.val = delta.val + r.val + 2 ^ (m + 1) - 1 by omega]
      exact skew_coef e.exp e.log skew ht hs (m + 1) _ (by omega) (by rw [e4] ; exact hdvd)
        (by rw [show m + 1 + 1 = m + 2 by rfl, e4]; omega)
    have c23 : coef l23.val = w ((delta.val + r.val + 2 * 2 ^ m) >>> m) := by
      rw [skew_index skew i4 l23 (by omega) hl23,
        show i4.val = delta.val + r.val + 2 * 2 ^ m + 2 ^ m - 1 by omega]
      exact skew_coef e.exp e.log skew ht hs m _ (by omega)
        (by rw [← e2]; exact Nat.dvd_add hdvd1 (dvd_refl _)) (by omega)
    step with fft_passes_loop0_loop0_loop0.spec e pos dist r l01 l02 l23 r ht (by omega)
      (Nat.le_refl _) (by omega) (by omega) as ⟨e1, hs1, hv1, hf1⟩
    step as ⟨r1, hr1⟩
    have hblocks := fft_quad_block V delta.val pos.val e e1 m r.val hm (by rw [e4]; exact hdvd)
      (fun j hj => by
        have := hv1 (r.val + j) (by omega) (by omega)
        rw [c01, c23, c02, hd, ← Nat.add_assoc] at this
        exact this)
      (hB r.val hr (Nat.le_refl _) hlt)
    have hframe : ∀ k, (k < pos.val + r.val ∨ pos.val + r.val + 4 * 2 ^ m ≤ k) →
        g e1 k = g e k := fun k hk =>
      hf1 k (fun j hj1 hj2 => by unfold QuadIdx; omega)
    step with fft_passes_loop0_loop0.spec e1 skew pos trunc delta dist4 dist r1 V n m
      (hs1.tables ht) (by rw [hs1.2.2]; exact hs) hm hd hd4 hn hdel hbound
      (by rw [hs1.1]; exact hlen) htr (by rw [hr1, hd4]; exact Nat.dvd_add hr (dvd_refl _))
      (by
        intro ρ hρ hρr hρt
        by_cases hlo : ρ < r.val
        · have : ρ + 2 ^ m ≤ r.val :=
            dvd_step _ _ _ hρ (Dvd.dvd.trans ⟨4, by ring⟩ hr) hlo
          exact (hA ρ hρ hlo hρt).congr (fun j hj => hframe _ (by omega))
        · obtain ⟨a, ha⟩ := hρ
          obtain ⟨b, hb⟩ := hr
          have hb' : r.val = 2 ^ m * (4 * b) := by rw [hb]; ring
          have hb4 : 2 ^ m * (4 * b + 4) = 2 ^ m * (4 * b) + 4 * 2 ^ m := by ring
          have h1 : 2 ^ m * (4 * b) ≤ 2 ^ m * a := by omega
          have h2 : 2 ^ m * a < 2 ^ m * (4 * b + 4) := by omega
          have h3 := Nat.le_of_mul_le_mul_left h1 hdpos
          have h4 := Nat.lt_of_mul_lt_mul_left h2
          obtain h | h | h | h :
              a = 4 * b ∨ a = 4 * b + 1 ∨ a = 4 * b + 2 ∨ a = 4 * b + 3 := by
            omega
          · rw [show ρ = r.val by rw [ha, h, hb]; ring]
            exact hblocks.1
          · rw [show ρ = r.val + 2 ^ m by rw [ha, h, hb]; ring]
            exact hblocks.2.1
          · rw [show ρ = r.val + 2 * 2 ^ m by rw [ha, h, hb]; ring]
            exact hblocks.2.2.1
          · rw [show ρ = r.val + 3 * 2 ^ m by rw [ha, h, hb]; ring]
            exact hblocks.2.2.2)
      (by
        intro ρ hρ hρr hρt
        exact (hB ρ hρ (by omega) hρt).congr (fun j hj => hframe _ (by omega)))
      as ⟨o, hso, hbo, hfo⟩
    refine ⟨hs1.trans hso, hbo, ?_⟩
    intro k hk
    rw [hfo k (by omega), hframe k (by omega)]
  · step*
    refine ⟨Same.refl e, fun ρ hρ hρt => hA ρ hρ (by scalar_tac) hρt, fun _ _ => trivial⟩
termination_by trunc.val - r.val
decreasing_by scalar_decr_tac

theorem fft_passes_loop0.spec (e : Elements) (skew : SkewT)
    (pos trunc delta dist4 dist : Std.Usize) (V : Nat → GF) (n k : Nat)
    (ht : TableSpec e.exp e.log) (hs : SkewSpec e.log skew) (hk : k ≤ 16)
    (hd4 : dist4.val = 2 ^ k) (hd : dist.val = 2 ^ k / 4) (hn : 2 ^ k ∣ n)
    (hdel : 2 ^ k ∣ delta.val) (hbound : delta.val + n ≤ 65536)
    (hlen : pos.val + n ≤ e.data.val.length) (htr : trunc.val ≤ n)
    (hinv : ∀ ρ, 2 ^ k ∣ ρ → ρ < trunc.val → Blk V delta.val pos.val (2 ^ k) e ρ) :
    engine.transform.fft_passes_loop0 QInst e skew pos trunc delta dist4 dist ⦃ res =>
      Same e res.2 ∧ (res.1.val = 1 ∨ res.1.val = 2) ∧ res.1.val ∣ n ∧
      res.1.val ∣ delta.val ∧
      (∀ ρ, res.1.val ∣ ρ → ρ < trunc.val →
        Blk V delta.val pos.val res.1.val res.2 ρ) ∧
      ∀ i, (i < pos.val ∨ pos.val + n ≤ i) → g res.2 i = g e i ⦄ := by
  unfold engine.transform.fft_passes_loop0
  have hnb := numBits_ge
  split
  · have hne : dist.val ≠ 0 := by scalar_tac
    have hk2 : 2 ≤ k := by
      by_contra hc
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp at hd <;> omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have e4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_succ, pow_succ]; ring
    rw [e4] at hd4 hd hn hdel hinv
    have hd' : dist.val = 2 ^ m := by rw [hd]; omega
    step with fft_passes_loop0_loop0.spec e skew pos trunc delta dist4 dist 0#usize V n m ht hs
      hk hd' hd4 hn hdel hbound hlen htr (by simp) (by intro ρ _ h; simp at h)
      (by intro ρ hρ _ hρt; exact hinv ρ hρ hρt) as ⟨e1, hs1, hb1, hf1⟩
    step as ⟨dist1, hdist1, _⟩
    have hd1 : dist1.val = 2 ^ m / 4 := by
      rw [hdist1, Nat.shiftRight_eq_div_pow, hd']
    step with fft_passes_loop0.spec e1 skew pos trunc delta dist dist1 V n m (hs1.tables ht)
      (by rw [hs1.2.2]; exact hs) (by omega) hd' hd1 (Dvd.dvd.trans ⟨4, by ring⟩ hn)
      (Dvd.dvd.trans ⟨4, by ring⟩ hdel) hbound (by rw [hs1.1]; exact hlen) htr hb1
      as ⟨res, hsr, hres, hrn, hrd, hbr, hfr⟩
    refine ⟨hs1.trans hsr, hres, hrn, hrd, hbr, ?_⟩
    intro i hi
    rw [hfr i hi, hf1 i (by simp; omega)]
  · have h0 : dist.val = 0 := by scalar_tac
    have hk1 : k = 0 ∨ k = 1 := by
      by_contra hc
      have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [Nat.reducePow] at h4
      omega
    step*
    refine ⟨Same.refl e, ?_, ?_, ?_, ?_, fun _ _ => trivial⟩
    · rcases hk1 with rfl | rfl
      · left; rw [hd4]; rfl
      · right; rw [hd4]; rfl
    · rw [hd4]
      exact hn
    · rw [hd4]
      exact hdel
    · rw [hd4]
      exact hinv
termination_by k

theorem blk_one (V : Nat → GF) (delta pos : Nat) (e : Elements) (r : Nat) :
    Blk V delta pos 1 e r ↔ g e (pos + r) = V r := by
  unfold Blk
  constructor
  · intro h
    have := h 0 (by decide)
    rwa [novEval_one] at this
  · intro h t ht
    obtain rfl : t = 0 := by omega
    rw [novEval_one]
    exact h

theorem blk_two (V : Nat → GF) (delta pos : Nat) (e o : Elements) (r : Nat)
    (hdvd : 2 ∣ delta + r) (h : Blk V delta pos 2 e r)
    (hb : Bfly (w (delta + r)) (pos + r) (pos + r + 1) e o) :
    g o (pos + r) = V r ∧ g o (pos + r + 1) = V (r + 1) := by
  obtain ⟨_, b1, b2, _⟩ := hb
  have L := fft_layer_block (blk e (pos + r)) (blk o (pos + r)) 0 (delta + r) (by decide)
    (by simpa using hdvd) (by
      intro j hj
      obtain rfl : j = 0 := by simpa using hj
      exact ⟨b1, b2⟩) 0 (by decide)
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  simp only [pow_zero, zero_add, Nat.add_zero, novEval_one, pow_one] at L
  rw [Nat.add_zero] at h0
  exact ⟨L.1.trans h0, L.2.trans h1⟩

theorem fft_last_layer_loop.spec (e : Elements) (skew : SkewT)
    (pos trunc delta r : Std.Usize) (V : Nat → GF) (n : Nat)
    (ht : TableSpec e.exp e.log) (hs : SkewSpec e.log skew) (hn : 2 ∣ n)
    (hdel : 2 ∣ delta.val) (hbound : delta.val + n ≤ 65536)
    (hlen : pos.val + n ≤ e.data.val.length) (htr : trunc.val ≤ n) (hr : 2 ∣ r.val)
    (hA : ∀ ρ, ρ < r.val → ρ < trunc.val → g e (pos.val + ρ) = V ρ)
    (hB : ∀ ρ, 2 ∣ ρ → r.val ≤ ρ → ρ < trunc.val → Blk V delta.val pos.val 2 e ρ) :
    engine.transform.fft_last_layer_loop BInst e skew pos trunc delta r ⦃ o =>
      Same e o ∧ (∀ ρ, ρ < trunc.val → g o (pos.val + ρ) = V ρ) ∧
      ∀ k, (k < pos.val + r.val ∨ pos.val + n ≤ k) → g o k = g e k ⦄ := by
  unfold engine.transform.fft_last_layer_loop
  split
  · have hlt : r.val < trunc.val := by scalar_tac
    have hfit : r.val + 2 ≤ n := dvd_step _ _ _ hr hn (by omega)
    have hdvd : 2 ∣ delta.val + r.val := Nat.dvd_add hdel hr
    step as ⟨i, hi⟩
    step as ⟨l, hl⟩
    step as ⟨x, hx⟩
    have c : coef l.val = w (delta.val + r.val) := by
      have h := skew_coef e.exp e.log skew ht hs 0 (delta.val + r.val) (by omega)
        (by simpa using hdvd) (by simp; omega)
      simp only [pow_zero, Nat.add_sub_cancel, Nat.shiftRight_zero] at h
      rw [skew_index skew i l (by omega) hl, show i.val = delta.val + r.val by omega]
      exact h
    have tail : ∀ e1 : Elements, Bfly (coef l.val) x.val (x.val + 1) e e1 → (do
        let r1 ← r + 2#usize
        engine.transform.fft_last_layer_loop BInst e1 skew pos trunc delta r1) ⦃ o =>
          Same e o ∧ (∀ ρ, ρ < trunc.val → g o (pos.val + ρ) = V ρ) ∧
          ∀ k, (k < pos.val + r.val ∨ pos.val + n ≤ k) → g o k = g e k ⦄ := by
      intro e1 hb
      rw [c, hx] at hb
      have hv := blk_two V delta.val pos.val e e1 r.val hdvd (hB r.val hr (Nat.le_refl _) hlt) hb
      obtain ⟨hs1, _, _, hf1⟩ := hb
      step as ⟨r1, hr1⟩
      step with fft_last_layer_loop.spec e1 skew pos trunc delta r1 V n (hs1.tables ht)
        (by rw [hs1.2.2]; exact hs) hn hdel hbound (by rw [hs1.1]; exact hlen) htr
        (by rw [hr1]; exact Nat.dvd_add hr (dvd_refl _))
        (by
          intro ρ hρ hρt
          by_cases h0 : ρ < r.val
          · rw [hf1 _ (by omega) (by omega)]
            exact hA ρ h0 hρt
          · by_cases h1 : ρ = r.val
            · rw [h1]; exact hv.1
            · rw [show ρ = r.val + 1 by omega]; exact hv.2)
        (by
          intro ρ hρ hρr hρt
          exact (hB ρ hρ (by omega) hρt).congr (fun j hj => hf1 _ (by omega) (by omega)))
        as ⟨o, hso, hbo, hfo⟩
      refine ⟨hs1.trans hso, hbo, ?_⟩
      intro k hk
      rw [hfo k (by omega), hf1 k (by omega) (by omega)]
    split
    · have hmod : l = engine.field.GF_MODULUS := by assumption
      step as ⟨i1, hi1⟩
      rw [show Commonware_verification_reed_solomonEngineTransformButterflies.xor e i1 x =
        fbf e x i1 l by simp only [fbf, hmod, ↓reduceIte]]
      step with fbf.spec e x i1 l ht (by omega) (by omega) as ⟨e1, hb⟩
      rw [hi1] at hb
      exact tail e1 hb
    · have hmod : ¬ l = engine.field.GF_MODULUS := by assumption
      step as ⟨i1, hi1⟩
      rw [show Commonware_verification_reed_solomonEngineTransformButterflies.fft_butterfly
        e x i1 l = fbf e x i1 l by simp only [fbf, hmod, ↓reduceIte]]
      step with fbf.spec e x i1 l ht (by omega) (by omega) as ⟨e1, hb⟩
      rw [hi1] at hb
      exact tail e1 hb
  · step*
    exact ⟨Same.refl e, fun ρ hρt => hA ρ (by scalar_tac) hρt, fun _ _ => trivial⟩
termination_by trunc.val - r.val
decreasing_by scalar_decr_tac

/-- The FFT of the `Scalar` schedule evaluates: output `t` below `trunc` is the value at the
point `delta + t` of the polynomial whose coefficients are the input block. -/
theorem fft.spec (e : Elements) (skew : SkewT) (pos size trunc delta : Std.Usize) (k : Nat)
    (ht : TableSpec e.exp e.log) (hs : SkewSpec e.log skew) (hk : k ≤ 16)
    (hsize : size.val = 2 ^ k) (htr : trunc.val ≤ size.val)
    (hlen : pos.val + size.val ≤ e.data.val.length) (hdel : size.val ∣ delta.val)
    (hbound : delta.val + size.val ≤ 65536) :
    engine.transform.fft QInst e skew pos size trunc delta ⦃ o => Same e o ∧
      (∀ i, (i < pos.val ∨ pos.val + size.val ≤ i) → g o i = g e i) ∧
      ∀ t < trunc.val,
        g o (pos.val + t) = novEval (blk e pos.val) size.val (delta.val + t) ⦄ := by
  unfold engine.transform.fft engine.transform.fft_passes
  have hnb := numBits_ge
  step as ⟨dist, hdist, _⟩
  have hd : dist.val = 2 ^ k / 4 := by rw [hdist, Nat.shiftRight_eq_div_pow, hsize]
  step with fft_passes_loop0.spec e skew pos trunc delta size dist
    (fun u => novEval (blk e pos.val) size.val (delta.val + u)) size.val k ht hs hk hsize hd
    (by rw [hsize]) (by rw [← hsize]; exact hdel) hbound hlen htr (by
      intro ρ hρ hρt
      have h0 : ρ = 0 := Nat.eq_zero_of_dvd_of_lt hρ (by omega)
      subst h0
      intro t _
      simp only [Nat.add_zero, Nat.zero_add, hsize]) as ⟨d4, e1, hs1, hres, hdn, hdd, hb1, hf1⟩
  split
  · have h2 : d4.val = 2 := by
      have h : d4 = 2#usize := by assumption
      rw [h]
      rfl
    rw [h2] at hb1 hdn hdd
    unfold engine.transform.fft_last_layer
    step with fft_last_layer_loop.spec e1 skew pos trunc delta 0#usize
      (fun u => novEval (blk e pos.val) size.val (delta.val + u)) size.val (hs1.tables ht)
      (by rw [hs1.2.2]; exact hs) hdn hdd hbound (by rw [hs1.1]; exact hlen) htr (by simp)
      (by intro ρ h; simp at h) (by intro ρ hρ _ hρt; exact hb1 ρ hρ hρt)
      as ⟨o, hso, hbo, hfo⟩
    refine ⟨hs1.trans hso, ?_, hbo⟩
    intro i hi
    rw [hfo i (by simp; omega), hf1 i hi]
  · have h1 : d4.val = 1 := by
      have h : ¬ d4 = 2#usize := by assumption
      rcases hres with h' | h'
      · exact h'
      · exact absurd (UScalar.eq_of_val_eq h') h
    rw [h1] at hb1
    step*
    exact ⟨hs1, hf1, fun t ht => (blk_one _ _ _ _ _).mp (hb1 t (one_dvd _) ht)⟩

/-! ## The IFFT -/

theorem sh3 (e : Elements) (s : GF) {i i' k k' l l' : Nat} (hi : i = i') (hk : k = k')
    (hl : l = l') : g e i + s * (g e k + g e l) = g e i' + s * (g e k' + g e l') := by
  rw [hi, hk, hl]

theorem sh4 (e : Elements) {i i' k k' : Nat} (hi : i = i') (hk : k = k') :
    g e i + g e k = g e i' + g e k' := by rw [hi, hk]

/-- Two IFFT layers turn the coefficients of the quarters of a block of `4 * 2^m` into those
of the block. -/
theorem ifft_quad_block (V : Nat → GF) (delta pos : Nat) (e o : Elements) (m r : Nat)
    (hm : m + 2 ≤ 16) (hdiv : 2 ^ (m + 2) ∣ delta + r)
    (hq : ∀ j < 2 ^ m, IQuadVals (w ((delta + r) >>> m)) (w ((delta + r + 2 * 2 ^ m) >>> m))
      (w ((delta + r) >>> (m + 1))) (pos + r + j) (2 ^ m) e o)
    (h0 : Blk V delta pos (2 ^ m) e r) (h1 : Blk V delta pos (2 ^ m) e (r + 2 ^ m))
    (h2 : Blk V delta pos (2 ^ m) e (r + 2 * 2 ^ m))
    (h3 : Blk V delta pos (2 ^ m) e (r + 3 * 2 ^ m)) :
    Blk V delta pos (4 * 2 ^ m) o r := by
  have e2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have e4 : 2 ^ (m + 1 + 1) = 4 * 2 ^ m := by rw [pow_succ, pow_succ]; ring
  generalize hd : 2 ^ m = d at *
  have hdpos : 0 < d := by rw [← hd]; positivity
  generalize hs02 : w ((delta + r) >>> (m + 1)) = s02 at *
  generalize hs01 : w ((delta + r) >>> m) = s01 at *
  generalize hs23 : w ((delta + r + 2 * d) >>> m) = s23 at *
  have hdiv1 : 2 ^ (m + 1) ∣ delta + r := Dvd.dvd.trans (pow_dvd_pow 2 (by omega)) hdiv
  have hdiv3 : 2 ^ (m + 1) ∣ delta + r + 2 * d := by
    rw [← e2]
    exact Nat.dvd_add hdiv1 (dvd_refl _)
  let b : Nat → GF := fun u =>
    if u < d then g e (pos + r + u) + s01 * (g e (pos + r + u + d) + g e (pos + r + u))
    else if u < 2 * d then g e (pos + r + u) + g e (pos + r + u - d)
    else if u < 3 * d then g e (pos + r + u) + s23 * (g e (pos + r + u + d) + g e (pos + r + u))
    else g e (pos + r + u) + g e (pos + r + u - d)
  have B0 : ∀ j < d, b j =
      g e (pos + r + j) + s01 * (g e (pos + r + j + d) + g e (pos + r + j)) :=
    fun j hj => by simp only [b, hj, ↓reduceIte]
  have B1 : ∀ j < d, b (j + d) = g e (pos + r + j + d) + g e (pos + r + j) := fun j hj => by
    have c1 : ¬ j + d < d := by omega
    have c2 : j + d < 2 * d := by omega
    simp only [b, c1, c2, ↓reduceIte]
    exact sh4 e (by omega) (by omega)
  have B2 : ∀ j < d, b (j + 2 * d) = g e (pos + r + j + 2 * d) +
      s23 * (g e (pos + r + j + 3 * d) + g e (pos + r + j + 2 * d)) := fun j hj => by
    have c1 : ¬ j + 2 * d < d := by omega
    have c2 : ¬ j + 2 * d < 2 * d := by omega
    have c3 : j + 2 * d < 3 * d := by omega
    simp only [b, c1, c2, c3, ↓reduceIte]
    exact sh3 e s23 (by omega) (by omega) (by omega)
  have B3 : ∀ j < d, b (j + d + 2 * d) =
      g e (pos + r + j + 3 * d) + g e (pos + r + j + 2 * d) := fun j hj => by
    have c1 : ¬ j + d + 2 * d < d := by omega
    have c2 : ¬ j + d + 2 * d < 2 * d := by omega
    have c3 : ¬ j + d + 2 * d < 3 * d := by omega
    simp only [b, c1, c2, c3, ↓reduceIte]
    exact sh4 e (by omega) (by omega)
  have L1 := ifft_layer_block (blk e (pos + r)) b m (delta + r) (by omega) hdiv1 (by
    intro j hj
    rw [hd] at hj ⊢
    rw [hs01]
    constructor
    · show b (j + d) = g e (pos + r + (j + d)) + g e (pos + r + j)
      rw [B1 j hj]
      exact sh4 e (by omega) rfl
    · show b j = g e (pos + r + j) + s01 * b (j + d)
      rw [B0 j hj, B1 j hj])
  have L3 := ifft_layer_block (blk e (pos + (r + 2 * d))) (fun j => b (j + 2 * d)) m
    (delta + r + 2 * d) (by omega) hdiv3 (by
    intro j hj
    rw [hd] at hj ⊢
    rw [hs23]
    constructor
    · show b (j + d + 2 * d) = g e (pos + (r + 2 * d) + (j + d)) + g e (pos + (r + 2 * d) + j)
      rw [B3 j hj]
      exact sh4 e (by omega) (by omega)
    · show b (j + 2 * d) = g e (pos + (r + 2 * d) + j) + s23 * b (j + d + 2 * d)
      rw [B2 j hj, B3 j hj, g_congr e (show pos + (r + 2 * d) + j = pos + r + j + 2 * d by omega)])
  have L2 := ifft_layer_block b (blk o (pos + r)) (m + 1) (delta + r) (by omega) hdiv (by
    intro j hj
    rw [e2] at hj ⊢
    rw [hs02]
    by_cases hjd : j < d
    · obtain ⟨q1, q2, q3, q4⟩ := hq j hjd
      constructor
      · show g o (pos + r + (j + 2 * d)) = b (j + 2 * d) + b j
        rw [B2 j hjd, B0 j hjd,
          g_congr o (show pos + r + (j + 2 * d) = pos + r + j + 2 * d by omega)]
        exact q3
      · show g o (pos + r + j) = b j + s02 * g o (pos + r + (j + 2 * d))
        rw [B0 j hjd, g_congr o (show pos + r + (j + 2 * d) = pos + r + j + 2 * d by omega)]
        exact q4
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + d := ⟨j - d, by omega⟩
      have hj' : j' < d := by omega
      obtain ⟨q1, q2, q3, q4⟩ := hq j' hj'
      constructor
      · show g o (pos + r + (j' + d + 2 * d)) = b (j' + d + 2 * d) + b (j' + d)
        rw [B3 j' hj', B1 j' hj',
          g_congr o (show pos + r + (j' + d + 2 * d) = pos + r + j' + 3 * d by omega)]
        exact q1
      · show g o (pos + r + (j' + d)) = b (j' + d) + s02 * g o (pos + r + (j' + d + 2 * d))
        rw [B1 j' hj', g_congr o (show pos + r + (j' + d + 2 * d) = pos + r + j' + 3 * d by omega),
          g_congr o (show pos + r + (j' + d) = pos + r + j' + d by omega)]
        exact q2)
  rw [hd] at L1 L3
  rw [e2] at L1 L2 L3
  rw [e4] at L2
  intro t ht
  by_cases c1 : t < d
  · rw [(L2 t (by omega)).1, (L1 t c1).1]
    exact h0 t c1
  by_cases c2 : t < 2 * d
  · obtain ⟨t', rfl⟩ : ∃ t', t = d + t' := ⟨t - d, by omega⟩
    have ht' : t' < d := by omega
    have a2 := (L2 (d + t') (by omega)).1
    have a1 := (L1 t' ht').2
    have a0 := h1 t' ht'
    rw [show delta + r + (d + t') = delta + r + d + t' by omega] at a2 ⊢
    rw [show delta + (r + d) + t' = delta + r + d + t' by omega] at a0
    rw [show r + (d + t') = r + d + t' by omega, a2, a1, ← a0]
    exact novEval_congr _ _ _ _ (fun j _ => g_congr e (by omega))
  by_cases c3 : t < 3 * d
  · obtain ⟨t', rfl⟩ : ∃ t', t = 2 * d + t' := ⟨t - 2 * d, by omega⟩
    have ht' : t' < d := by omega
    have a2 := (L2 t' (by omega)).2
    have a1 := (L3 t' ht').1
    have a0 := h2 t' ht'
    rw [show delta + (r + 2 * d) + t' = delta + r + 2 * d + t' by omega] at a0
    rw [show delta + r + (2 * d + t') = delta + r + 2 * d + t' by omega,
      show r + (2 * d + t') = r + 2 * d + t' by omega, a2, a1, ← a0]
  · obtain ⟨t', rfl⟩ : ∃ t', t = 3 * d + t' := ⟨t - 3 * d, by omega⟩
    have ht' : t' < d := by omega
    have a2 := (L2 (d + t') (by omega)).2
    have a1 := (L3 t' ht').2
    have a0 := h3 t' ht'
    rw [show delta + r + 2 * d + (d + t') = delta + r + 2 * d + d + t' by omega] at a2
    rw [show delta + (r + 3 * d) + t' = delta + r + 2 * d + d + t' by omega] at a0
    rw [show delta + r + (3 * d + t') = delta + r + 2 * d + d + t' by omega,
      show r + (3 * d + t') = r + 3 * d + t' by omega, a2, a1, ← a0]
    exact novEval_congr _ _ _ _ (fun j _ => g_congr e (by omega))

/-- The `B` shards from `pos + r` on are zero. -/
def ZeroBlk (pos B : Nat) (e : Elements) (r : Nat) : Prop := ∀ t < B, g e (pos + r + t) = 0

theorem blk_zero (V : Nat → GF) (delta pos B : Nat) (e : Elements) (r : Nat)
    (hz : ZeroBlk pos B e r) (hV : ∀ t < B, V (r + t) = 0) : Blk V delta pos B e r := by
  intro t ht
  rw [hV t ht, novEval_congr (blk e (pos + r)) (fun _ => 0) _ _ hz]
  unfold novEval
  simp

theorem ifft_passes_loop0_loop0.spec (e : Elements) (skew : SkewT)
    (pos trunc delta dist dist4 r : Std.Usize) (V : Nat → GF) (n m : Nat)
    (ht : TableSpec e.exp e.log) (hs : SkewSpec e.log skew) (hm : m + 2 ≤ 16)
    (hd : dist.val = 2 ^ m) (hd4 : dist4.val = 4 * 2 ^ m) (hn : 4 * 2 ^ m ∣ n)
    (hdel : 4 * 2 ^ m ∣ delta.val) (hbound : delta.val + n ≤ 65536)
    (hlen : pos.val + n ≤ e.data.val.length) (htr : trunc.val ≤ n) (hr : 4 * 2 ^ m ∣ r.val)
    (hV : ∀ u, trunc.val ≤ u → u < n → V u = 0)
    (hA : ∀ ρ, 4 * 2 ^ m ∣ ρ → ρ < r.val → ρ < n →
      Blk V delta.val pos.val (4 * 2 ^ m) e ρ)
    (hB : ∀ ρ, 2 ^ m ∣ ρ → r.val ≤ ρ → ρ < n → Blk V delta.val pos.val (2 ^ m) e ρ)
    (hZ : ∀ ρ, 4 * 2 ^ m ∣ ρ → trunc.val ≤ ρ → ρ < n →
      ZeroBlk pos.val (4 * 2 ^ m) e ρ) :
    engine.transform.ifft_passes_loop0_loop0 QInst e skew pos trunc delta dist dist4 r ⦃ o =>
      Same e o ∧
      (∀ ρ, 4 * 2 ^ m ∣ ρ → ρ < n → Blk V delta.val pos.val (4 * 2 ^ m) o ρ) ∧
      (∀ ρ, 4 * 2 ^ m ∣ ρ → trunc.val ≤ ρ → ρ < n →
        ZeroBlk pos.val (4 * 2 ^ m) o ρ) ∧
      ∀ k, (k < pos.val + r.val ∨ pos.val + n ≤ k) → g o k = g e k ⦄ := by
  unfold engine.transform.ifft_passes_loop0_loop0
  have e2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have e4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_succ, pow_succ]; ring
  have hdpos : 0 < 2 ^ m := by positivity
  split
  · have hlt : r.val < trunc.val := by scalar_tac
    have hfit : r.val + 4 * 2 ^ m ≤ n := dvd_step _ _ _ hr hn (by omega)
    have hdvd : 4 * 2 ^ m ∣ delta.val + r.val := Nat.dvd_add hdel hr
    have hdvd1 : 2 ^ (m + 1) ∣ delta.val + r.val :=
      Dvd.dvd.trans ⟨2, by rw [e2]; ring⟩ hdvd
    have hrd : 2 ^ m ∣ r.val := Dvd.dvd.trans ⟨4, by ring⟩ hr
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨base, hbase⟩
    step as ⟨l01, hl01⟩
    step as ⟨i2, hi2⟩
    step as ⟨l02, hl02⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨l23, hl23⟩
    have c01 : coef l01.val = w ((delta.val + r.val) >>> m) := by
      rw [skew_index skew base l01 (by omega) hl01,
        show base.val = delta.val + r.val + 2 ^ m - 1 by omega]
      exact skew_coef e.exp e.log skew ht hs m _ (by omega) hdvd1 (by omega)
    have c02 : coef l02.val = w ((delta.val + r.val) >>> (m + 1)) := by
      rw [skew_index skew i2 l02 (by omega) hl02,
        show i2.val = delta.val + r.val + 2 ^ (m + 1) - 1 by omega]
      exact skew_coef e.exp e.log skew ht hs (m + 1) _ (by omega) (by rw [e4] ; exact hdvd)
        (by rw [show m + 1 + 1 = m + 2 by rfl, e4]; omega)
    have c23 : coef l23.val = w ((delta.val + r.val + 2 * 2 ^ m) >>> m) := by
      rw [skew_index skew i4 l23 (by omega) hl23,
        show i4.val = delta.val + r.val + 2 * 2 ^ m + 2 ^ m - 1 by omega]
      exact skew_coef e.exp e.log skew ht hs m _ (by omega)
        (by rw [← e2]; exact Nat.dvd_add hdvd1 (dvd_refl _)) (by omega)
    step with ifft_passes_loop0_loop0_loop0.spec e pos dist r l01 l02 l23 r ht (by omega)
      (Nat.le_refl _) (by omega) (by omega) as ⟨e1, hs1, hv1, hf1⟩
    step as ⟨r1, hr1⟩
    have hblock := ifft_quad_block V delta.val pos.val e e1 m r.val hm (by rw [e4]; exact hdvd)
      (fun j hj => by
        have := hv1 (r.val + j) (by omega) (by omega)
        rw [c01, c23, c02, hd, ← Nat.add_assoc] at this
        exact this)
      (hB r.val hrd (Nat.le_refl _) (by omega))
      (hB _ (Nat.dvd_add hrd (dvd_refl _)) (by omega) (by omega))
      (hB _ (Nat.dvd_add hrd ⟨2, by ring⟩) (by omega) (by omega))
      (hB _ (Nat.dvd_add hrd ⟨3, by ring⟩) (by omega) (by omega))
    have hframe : ∀ k, (k < pos.val + r.val ∨ pos.val + r.val + 4 * 2 ^ m ≤ k) →
        g e1 k = g e k := fun k hk =>
      hf1 k (fun j hj1 hj2 => by unfold QuadIdx; omega)
    step with ifft_passes_loop0_loop0.spec e1 skew pos trunc delta dist dist4 r1 V n m
      (hs1.tables ht) (by rw [hs1.2.2]; exact hs) hm hd hd4 hn hdel hbound
      (by rw [hs1.1]; exact hlen) htr (by rw [hr1, hd4]; exact Nat.dvd_add hr (dvd_refl _)) hV
      (by
        intro ρ hρ hρr hρn
        by_cases hlo : ρ < r.val
        · have := dvd_step _ _ _ hρ hr hlo
          exact (hA ρ hρ hlo hρn).congr (fun j hj => hframe _ (by omega))
        · have : ρ = r.val := by
            by_contra hne
            have := dvd_step _ _ _ hr hρ (by omega)
            omega
          rw [this]
          exact hblock)
      (by
        intro ρ hρ hρr hρn
        exact (hB ρ hρ (by omega) hρn).congr (fun j hj => hframe _ (by omega)))
      (by
        intro ρ hρ hρt hρn t ht
        have := dvd_step _ _ _ hr hρ (by omega)
        rw [hframe _ (by omega)]
        exact hZ ρ hρ hρt hρn t ht)
      as ⟨o, hso, hbo, hzo, hfo⟩
    refine ⟨hs1.trans hso, hbo, hzo, ?_⟩
    intro k hk
    rw [hfo k (by omega), hframe k (by omega)]
  · have hge : trunc.val ≤ r.val := by scalar_tac
    step*
    refine ⟨Same.refl e, ?_, hZ, fun _ _ => trivial⟩
    intro ρ hρ hρn
    by_cases hlo : ρ < r.val
    · exact hA ρ hρ hlo hρn
    · have := dvd_step _ _ _ hρ hn hρn
      exact blk_zero V _ _ _ e ρ (hZ ρ hρ (by omega) hρn)
        (fun t ht => hV _ (by omega) (by omega))
termination_by trunc.val - r.val
decreasing_by scalar_decr_tac

theorem ifft_passes_loop0.spec (e : Elements) (skew : SkewT)
    (pos size trunc delta dist dist4 : Std.Usize) (V : Nat → GF) (k m j : Nat)
    (ht : TableSpec e.exp e.log) (hs : SkewSpec e.log skew) (hk : k ≤ 16)
    (hsize : size.val = 2 ^ k) (hj : m + j = k + 1) (hj1 : 1 ≤ j)
    (hd : dist.val = 2 ^ m) (hd4 : dist4.val = 4 * 2 ^ m)
    (hdel : size.val ∣ delta.val) (hbound : delta.val + size.val ≤ 65536)
    (hlen : pos.val + size.val ≤ e.data.val.length) (htr : trunc.val ≤ size.val)
    (hV : ∀ u, trunc.val ≤ u → u < size.val → V u = 0)
    (hinv : ∀ ρ, 2 ^ m ∣ ρ → ρ < size.val → Blk V delta.val pos.val (2 ^ m) e ρ)
    (hZ : ∀ ρ, 2 ^ m ∣ ρ → trunc.val ≤ ρ → ρ < size.val →
      ZeroBlk pos.val (2 ^ m) e ρ) :
    engine.transform.ifft_passes_loop0 QInst e skew pos size trunc delta dist dist4 ⦃ res =>
      Same e res.2 ∧
      (∃ m', m' ≤ k ∧ k ≤ m' + 1 ∧ res.1.val = 2 ^ m' ∧
        ∀ ρ, 2 ^ m' ∣ ρ → ρ < size.val → Blk V delta.val pos.val (2 ^ m') res.2 ρ) ∧
      ∀ i, (i < pos.val ∨ pos.val + size.val ≤ i) → g res.2 i = g e i ⦄ := by
  unfold engine.transform.ifft_passes_loop0
  have hnb := numBits_ge
  have hsz := usize_size_ge
  have e4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_succ, pow_succ]; ring
  have hdpos : 0 < 2 ^ m := by positivity
  split
  · have hle : 2 ^ (m + 2) ≤ 2 ^ k := by
      rw [e4, ← hd4, ← hsize]
      scalar_tac
    have hmk : m + 2 ≤ k := (Nat.pow_le_pow_iff_right (by decide)).mp hle
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    have hdvd : 4 * 2 ^ m ∣ size.val := by
      rw [← e4, hsize]
      exact pow_dvd_pow 2 hmk
    step with ifft_passes_loop0_loop0.spec e skew pos trunc delta dist dist4 0#usize V size.val m
      ht hs (by omega) hd hd4 hdvd (Dvd.dvd.trans hdvd hdel) hbound hlen htr (by simp) hV
      (by intro ρ _ h; simp at h) (by intro ρ hρ _ hρn; exact hinv ρ hρ hρn)
      (by
        intro ρ hρ hρt hρn t ht
        have hdm := Nat.div_add_mod t (2 ^ m)
        have hmod := Nat.mod_lt t hdpos
        have hfit := dvd_step _ _ _ hρ hdvd hρn
        have hq : 2 ^ m * (t / 2 ^ m) < 2 ^ m * 4 := by omega
        have hz := hZ (ρ + 2 ^ m * (t / 2 ^ m))
          (Nat.dvd_add (Dvd.dvd.trans ⟨4, by ring⟩ hρ) ⟨_, rfl⟩) (by omega) (by omega)
          (t % 2 ^ m) hmod
        rw [← hz]
        exact g_congr e (by omega))
      as ⟨e1, hs1, hb1, hz1, hf1⟩
    step as ⟨dist41, hdist41, _⟩
    have h41 : dist41.val = 4 * 2 ^ (m + 2) := by
      have h16 : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hk
      simp only [Nat.reducePow] at h16
      rw [hdist41, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), hd4, e4]
      ring
    step with ifft_passes_loop0.spec e1 skew pos size trunc delta dist4 dist41 V k (m + 2) j'
      (hs1.tables ht) (by rw [hs1.2.2]; exact hs) hk hsize (by omega) (by omega)
      (by rw [hd4, e4]) h41 hdel hbound (by rw [hs1.1]; exact hlen) htr hV
      (by rw [e4]; exact hb1) (by rw [e4]; exact hz1) as ⟨res, hsr, m', hm1, hm2, hm3, hm4, hfr⟩
    refine ⟨hs1.trans hsr, ⟨m', hm1, hm2, hm3, hm4⟩, ?_⟩
    intro i hi
    rw [hfr i hi, hf1 i (by simp; omega)]
  · have hgt : 2 ^ k < 2 ^ (m + 2) := by
      rw [e4, ← hd4, ← hsize]
      scalar_tac
    have hkm : k < m + 2 := (Nat.pow_lt_pow_iff_right (by decide)).mp hgt
    step*
    exact ⟨Same.refl e, ⟨m, by omega, by omega, hd, hinv⟩, fun _ _ => trivial⟩
termination_by j

/-- Element `i` of a slice, as a field element. -/
def gs (s : Slice Std.U16) (i : Nat) : GF := w (s.val[i]!).val

theorem gs_index (s : Slice Std.U16) (i : Nat) (h : i < s.val.length) :
    w (s.val[i]).val = gs s i := by
  simp [gs, List.getElem?_eq_getElem h]

theorem gs_set_eq (s : Slice Std.U16) (i : Std.Usize) (x : Std.U16)
    (hi : i.val < s.val.length) : gs (s.set i x) i.val = w x.val := by
  simp [gs, hi]

theorem gs_set_ne (s : Slice Std.U16) (i : Std.Usize) (x : Std.U16) (k : Nat)
    (h : k ≠ i.val) : gs (s.set i x) k = gs s k := by
  simp [gs, h]

theorem xor_range_loop.spec (data : Slice Std.U16) (x y count i : Std.Usize)
    (hi : i.val ≤ count.val) (hxy : y.val + count.val ≤ x.val)
    (hx : x.val + count.val ≤ data.val.length) :
    formal.environment.model.elements.xor_range_loop data x y count i ⦃ r => r.val.length = data.val.length ∧
      (∀ j, i.val ≤ j → j < count.val →
        gs r (x.val + j) = gs data (x.val + j) + gs data (y.val + j)) ∧
      ∀ k, (k < x.val + i.val ∨ x.val + count.val ≤ k) → gs r k = gs data k ⦄ := by
  unfold formal.environment.model.elements.xor_range_loop
  split
  · have hlt : i.val < count.val := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨value, hvalue⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4, _⟩
    step as ⟨s, hs⟩
    step as ⟨i5, hi5⟩
    subst hs
    have hi2' : i2.val < data.val.length := by omega
    step with xor_range_loop.spec (data.set i2 i4) x y count i5 (by omega) hxy (by simp; omega)
      as ⟨r, hlen, hv, hf⟩
    have e4 : i4 = i3 ^^^ value := UScalar.eq_of_val_eq hi4
    refine ⟨by rw [hlen]; simp, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hji : j = i.val
      · subst hji
        rw [hf _ (by omega), ← hi2, gs_set_eq _ _ _ hi2', e4, w_xor_u16, hi3, hvalue,
          gs_index _ _ hi2', gs_index _ _ (by omega), hi1]
      · rw [hv j (by omega) hj2, gs_set_ne _ _ _ _ (by omega), gs_set_ne _ _ _ _ (by omega)]
    · intro k hk
      rw [hf k (by omega), gs_set_ne _ _ _ _ (by omega)]
  · step*
termination_by count.val - i.val
decreasing_by scalar_decr_tac

theorem xor_within.spec (e : Elements) (x y count : Std.Usize)
    (hxy : y.val + count.val ≤ x.val) (hx : x.val + count.val ≤ e.data.val.length) :
    XInst.xor_within e x y count ⦃ o => Same e o ∧
      (∀ j < count.val, g o (x.val + j) = g e (x.val + j) + g e (y.val + j)) ∧
      ∀ k, (k < x.val ∨ x.val + count.val ≤ k) → g o k = g e k ⦄ := by
  show Commonware_verification_reed_solomonEngineTransformShardXor.xor_within
    e x y count ⦃ _ ⦄
  unfold Commonware_verification_reed_solomonEngineTransformShardXor.xor_within
  simp only [alloc.vec.Vec.deref_mut, lift]
  step with xor_range_loop.spec e.data.slice x y count 0#usize (by simp) hxy hx
    as ⟨r, hlen, hv, hf⟩
  exact ⟨⟨hlen, rfl, rfl⟩, fun j hj => hv j (by simp) hj, fun k hk => hf k (by simp; omega)⟩

theorem ifft_last_layer_loop.spec (e : Elements) (pos dist : Std.Usize) (l : Std.U16)
    (i : Std.Usize) (ht : TableSpec e.exp e.log) (hd : 0 < dist.val) (hi : i.val ≤ dist.val)
    (hb : pos.val + 2 * dist.val ≤ e.data.val.length) :
    engine.transform.ifft_last_layer_loop BInst e pos dist l i ⦃ o => Same e o ∧
      (∀ j, i.val ≤ j → j < dist.val →
        g o (pos.val + j + dist.val) = g e (pos.val + j + dist.val) + g e (pos.val + j) ∧
        g o (pos.val + j) = g e (pos.val + j) + gx l.val * g o (pos.val + j + dist.val)) ∧
      ∀ k, (∀ j, i.val ≤ j → j < dist.val →
          k ≠ pos.val + j ∧ k ≠ pos.val + j + dist.val) →
        g o k = g e k ⦄ := by
  unfold engine.transform.ifft_last_layer_loop
  split
  · have hlt : i.val < dist.val := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with ifft_butterfly.spec e i1 i2 l ht (by omega) (by omega) (by omega)
      as ⟨e1, hib⟩
    obtain ⟨hs1, b1, b2, hf1⟩ := hib
    step as ⟨i3, hi3⟩
    step with ifft_last_layer_loop.spec e1 pos dist l i3 (hs1.tables ht) hd (by omega)
      (by rw [hs1.1]; exact hb) as ⟨o, hso, hv, hf⟩
    rw [hi2, hi1] at b1 b2 hf1
    refine ⟨hs1.trans hso, ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hji : j = i.val
      · subst hji
        rw [hf _ (fun j _ _ => by omega), hf _ (fun j _ _ => by omega)]
        exact ⟨b1, b2⟩
      · have h := hv j (by omega) hj2
        rw [hf1 _ (by omega) (by omega), hf1 _ (by omega) (by omega)] at h
        exact h
    · intro k hk
      have h0 := hk i.val (Nat.le_refl _) hlt
      rw [hf k (fun j hj1 hj2 => hk j (by omega) hj2)]
      exact hf1 k h0.1 h0.2
  · step*
    exact ⟨Same.refl e, fun j h1 h2 => by scalar_tac, fun _ _ => trivial⟩
termination_by dist.val - i.val
decreasing_by scalar_decr_tac

theorem ifft_last_layer.spec (e : Elements) (skew : SkewT) (pos dist delta : Std.Usize)
    (V : Nat → GF) (m : Nat) (ht : TableSpec e.exp e.log) (hs : SkewSpec e.log skew)
    (hm : m + 1 ≤ 16) (hd : dist.val = 2 ^ m) (hdel : 2 ^ (m + 1) ∣ delta.val)
    (hbound : delta.val + 2 * 2 ^ m ≤ 65536)
    (hlen : pos.val + 2 * 2 ^ m ≤ e.data.val.length)
    (h0 : Blk V delta.val pos.val (2 ^ m) e 0) (h1 : Blk V delta.val pos.val (2 ^ m) e (2 ^ m)) :
    engine.transform.ifft_last_layer BInst XInst e skew pos dist delta ⦃ o => Same e o ∧
      Blk V delta.val pos.val (2 * 2 ^ m) o 0 ∧
      ∀ k, (k < pos.val ∨ pos.val + 2 * 2 ^ m ≤ k) → g o k = g e k ⦄ := by
  unfold engine.transform.ifft_last_layer
  have e2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hdpos : 0 < 2 ^ m := by positivity
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨l, hl⟩
  have c : coef l.val = w (delta.val >>> m) := by
    rw [skew_index skew i1 l (by omega) hl, show i1.val = delta.val + 2 ^ m - 1 by omega]
    exact skew_coef e.exp e.log skew ht hs m _ (by omega) hdel (by omega)
  have fin : ∀ o : Elements, Same e o →
      (∀ j < 2 ^ m, g o (pos.val + j + 2 ^ m) = g e (pos.val + j + 2 ^ m) + g e (pos.val + j) ∧
        g o (pos.val + j) = g e (pos.val + j) + coef l.val * g o (pos.val + j + 2 ^ m)) →
      (∀ k, (k < pos.val ∨ pos.val + 2 * 2 ^ m ≤ k) → g o k = g e k) →
      Same e o ∧ Blk V delta.val pos.val (2 * 2 ^ m) o 0 ∧
        ∀ k, (k < pos.val ∨ pos.val + 2 * 2 ^ m ≤ k) → g o k = g e k := by
    intro o hso hv hf
    refine ⟨hso, ?_, hf⟩
    have L := ifft_layer_block (blk e pos.val) (blk o pos.val) m delta.val (by omega) hdel (by
      intro j hj
      obtain ⟨v1, v2⟩ := hv j hj
      rw [c] at v2
      constructor
      · show g o (pos.val + (j + 2 ^ m)) = g e (pos.val + (j + 2 ^ m)) + g e (pos.val + j)
        rw [g_congr o (show pos.val + (j + 2 ^ m) = pos.val + j + 2 ^ m by omega),
          g_congr e (show pos.val + (j + 2 ^ m) = pos.val + j + 2 ^ m by omega)]
        exact v1
      · show g o (pos.val + j) = g e (pos.val + j) + _ * g o (pos.val + (j + 2 ^ m))
        rw [g_congr o (show pos.val + (j + 2 ^ m) = pos.val + j + 2 ^ m by omega)]
        exact v2)
    rw [e2] at L
    intro t ht'
    simp only [Nat.add_zero, Nat.zero_add]
    by_cases ct : t < 2 ^ m
    · have a0 := h0 t ct
      simp only [Nat.add_zero, Nat.zero_add] at a0
      rw [(L t ct).1, a0]
    · obtain ⟨t', rfl⟩ : ∃ t', t = 2 ^ m + t' := ⟨t - 2 ^ m, by omega⟩
      have ht2 : t' < 2 ^ m := by omega
      have a1 := h1 t' ht2
      rw [← Nat.add_assoc, (L t' ht2).2, ← a1]
      exact novEval_congr _ _ _ _ (fun j _ => g_congr e (by omega))
  split
  · have hmod : l.val = 65535 := (u16_modulus l).mp (by
      have h : l = engine.field.GF_MODULUS := by assumption
      simpa only [engine.field.GF_MODULUS] using h)
    step as ⟨i2, hi2⟩
    step with xor_within.spec e i2 pos dist (by omega) (by omega) as ⟨o, hso, hv, hf⟩
    apply fin o hso
    · intro j hj
      have hx := hv j (by omega)
      rw [hi2, hd] at hx
      have hy := hf (pos.val + j) (by omega)
      constructor
      · rw [g_congr o (show pos.val + j + 2 ^ m = pos.val + 2 ^ m + j by omega), hx]
        exact sh4 e (by omega) rfl
      · rw [hmod, coef_modulus, zero_mul, add_zero]
        exact hy
    · intro k hk
      exact hf k (by omega)
  · have hmod : l.val ≠ 65535 := fun h => by
      have hne : ¬ l = engine.field.GF_MODULUS := by assumption
      apply hne
      simp only [engine.field.GF_MODULUS]
      exact (u16_modulus l).mpr h
    step with ifft_last_layer_loop.spec e pos dist l 0#usize ht (by omega) (by simp) (by omega)
      as ⟨o, hso, hv, hf⟩
    apply fin o hso
    · intro j hj
      have h := hv j (by simp) (by omega)
      rw [hd] at h
      rw [coef_ne _ hmod]
      exact h
    · intro k hk
      exact hf k (fun j _ hj => by omega)

/-- The IFFT of the `Scalar` schedule interpolates: if the inputs from `trunc` on are zero, the
output block holds the coefficients of a polynomial whose value at the point `delta + t` is
input `t`, for every `t` of the block. -/
theorem ifft.spec (e : Elements) (skew : SkewT) (pos size trunc delta : Std.Usize) (k : Nat)
    (ht : TableSpec e.exp e.log) (hs : SkewSpec e.log skew) (hk : k ≤ 16)
    (hsize : size.val = 2 ^ k) (htr : trunc.val ≤ size.val)
    (hlen : pos.val + size.val ≤ e.data.val.length) (hdel : size.val ∣ delta.val)
    (hbound : delta.val + size.val ≤ 65536)
    (hz : ∀ t, trunc.val ≤ t → t < size.val → g e (pos.val + t) = 0) :
    engine.transform.ifft QInst XInst e skew pos size trunc delta ⦃ o => Same e o ∧
      (∀ i, (i < pos.val ∨ pos.val + size.val ≤ i) → g o i = g e i) ∧
      ∀ t < size.val,
        novEval (blk o pos.val) size.val (delta.val + t) = g e (pos.val + t) ⦄ := by
  unfold engine.transform.ifft
  step with ifft_passes_loop0.spec e skew pos size trunc delta 1#usize 4#usize
    (fun u => g e (pos.val + u)) k 0 (k + 1) ht hs hk hsize (by omega) (by omega) (by simp)
    (by simp) hdel hbound hlen htr hz
    (by intro ρ _ _; exact (blk_one _ _ _ _ _).mpr rfl)
    (by
      intro ρ _ hρt hρn t ht'
      obtain rfl : t = 0 := by simpa using ht'
      exact hz ρ hρt hρn) as ⟨d, e1, hs1, m', hm1, hm2, hm3, hm4, hf1⟩
  split
  · have hlt : d.val < size.val := by scalar_tac
    have hk' : k = m' + 1 := by
      have : m' < k := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (by
        rw [← hm3, ← hsize]
        exact hlt)
      omega
    subst hk'
    have e2 : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [pow_succ]; ring
    have hdpos : 0 < 2 ^ m' := by positivity
    step with ifft_last_layer.spec e1 skew pos d delta (fun u => g e (pos.val + u)) m'
      (hs1.tables ht) (by rw [hs1.2.2]; exact hs) hk hm3 (by rw [← hsize]; exact hdel)
      (by omega) (by rw [hs1.1]; omega) (hm4 0 (dvd_zero _) (by omega))
      (hm4 (2 ^ m') (dvd_refl _) (by omega)) as ⟨o, hso, hbo, hfo⟩
    refine ⟨hs1.trans hso, ?_, ?_⟩
    · intro i hi
      rw [hfo i (by omega), hf1 i hi]
    · intro t ht'
      have h := hbo t (by omega)
      simp only [Nat.add_zero, Nat.zero_add] at h
      rw [hsize, e2]
      exact h
  · have hge : size.val ≤ d.val := by scalar_tac
    have hk' : m' = k := by
      have : k ≤ m' := (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp (by
        rw [← hm3, ← hsize]
        exact hge)
      omega
    subst hk'
    have hdpos : 0 < 2 ^ m' := by positivity
    step*
    refine ⟨hs1, hf1, ?_⟩
    intro t ht'
    have h := hm4 0 (dvd_zero _) (by omega) t (by omega)
    simp only [Nat.add_zero, Nat.zero_add] at h
    rw [hsize]
    exact h

/-- The coefficients that the IFFT returns are the only ones with the given values. -/
theorem ifft_unique (e o : Elements) (c : Nat → GF) (pos size delta : Nat)
    (hbound : delta + size ≤ 65536)
    (ho : ∀ t < size, novEval (blk o pos) size (delta + t) = g e (pos + t))
    (hc : ∀ t < size, novEval c size (delta + t) = g e (pos + t)) :
    ∀ j < size, g o (pos + j) = c j :=
  novEval_block_inj (blk o pos) c size delta hbound (fun t ht => by rw [ho t ht, hc t ht])

/-- The IFFT of the output of a full FFT is the input of the FFT. -/
theorem ifft_fft (e e1 e2 : Elements) (pos size delta : Nat) (hbound : delta + size ≤ 65536)
    (h1 : ∀ t < size, g e1 (pos + t) = novEval (blk e pos) size (delta + t))
    (h2 : ∀ t < size, novEval (blk e2 pos) size (delta + t) = g e1 (pos + t)) :
    ∀ j < size, g e2 (pos + j) = g e (pos + j) :=
  ifft_unique e1 e2 (blk e pos) pos size delta hbound h2 (fun t ht => (h1 t ht).symm)

/-- The full FFT of the output of an IFFT is the input of the IFFT. -/
theorem fft_ifft (e e1 e2 : Elements) (pos size delta : Nat)
    (h1 : ∀ t < size, novEval (blk e1 pos) size (delta + t) = g e (pos + t))
    (h2 : ∀ t < size, g e2 (pos + t) = novEval (blk e1 pos) size (delta + t)) :
    ∀ t < size, g e2 (pos + t) = g e (pos + t) :=
  fun t ht => (h2 t ht).trans (h1 t ht)

/-- Equal field elements are equal shards. -/
theorem g_inj (e o : Elements) (i j : Nat) (h : g o i = g e j) :
    o.data.val[i]! = e.data.val[j]! := by
  apply UScalar.eq_of_val_eq
  rw [← gv_val, ← gv_val]
  exact congrArg GF.val h

end
end
end commonware_verification_reed_solomon.transform
