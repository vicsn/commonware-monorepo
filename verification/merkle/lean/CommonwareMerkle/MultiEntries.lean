module

public import CommonwareMerkle.MultiRebuild

/-! # The honest list of nodes

Pure models of `nodes_of` and `peak_nodes` in `storage/src/merkle/formal/environment/model.rs` and `selects`
in `storage/src/merkle/formal/claims/terms.rs`, and the specs that the extracted functions compute
them. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.formal
open formal_hash (bytes_eq same)
open claims.terms environment.model

variable {N D E : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

variable (law : Lawful H A nodes)

/-- The nodes of the honest subtree at `p` with `2 ^ n` leaves, the first at index `f`, in
postorder, each with its position and honest digest. -/
noncomputable def entriesN (els : List (alloc.vec.Vec Std.U8)) :
    Std.U64 → Nat → Nat → List (Std.U64 × D)
  | p, 0, f => [(p, treeN law (elemAt els) p 0 f)]
  | p, n + 1, f =>
    entriesN els (childrenN law p (n + 1)).1 n f ++
      entriesN els (childrenN law p (n + 1)).2 n (f + 2 ^ n) ++
      [(p, treeN law (elemAt els) p (n + 1) f)]

omit law in
/-- The honest digest of a peak. -/
noncomputable def peakDigestN (law : Lawful H A nodes) (els : List (alloc.vec.Vec Std.U8))
    (pk : element.Peak) : D :=
  treeN law (elemAt els) pk.position pk.height.val pk.start.val

/-- The nodes of the peaks, oldest first. -/
noncomputable def peakEntriesN (els : List (alloc.vec.Vec Std.U8)) :
    List element.Peak → List (Std.U64 × D)
  | [] => []
  | pk :: rest =>
    entriesN law els pk.position pk.height.val pk.start.val ++ peakEntriesN els rest

theorem entriesN_length (els : List (alloc.vec.Vec Std.U8)) (p : Std.U64) (n f : Nat) :
    (entriesN law els p n f).length = 2 ^ (n + 1) - 1 := by
  induction n generalizing p f with
  | zero => simp [entriesN]
  | succ n ih =>
    simp only [entriesN, List.length_append, ih, List.length_singleton]
    have : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
    have h2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
    omega

/-- The tree's root is the last node listed. -/
theorem entriesN_mem_root (els : List (alloc.vec.Vec Std.U8)) (p : Std.U64) (n f : Nat) :
    (p, treeN law (elemAt els) p n f) ∈ entriesN law els p n f := by
  cases n with
  | zero => simp [entriesN, treeN]
  | succ n => simp [entriesN, treeN]

/-- The nodes of a child are among the nodes of its parent. -/
theorem entriesN_children (els : List (alloc.vec.Vec Std.U8)) (p : Std.U64) (n f : Nat) :
    (∀ e ∈ entriesN law els (childrenN law p (n + 1)).1 n f, e ∈ entriesN law els p (n + 1) f) ∧
    (∀ e ∈ entriesN law els (childrenN law p (n + 1)).2 n (f + 2 ^ n),
      e ∈ entriesN law els p (n + 1) f) := by
  constructor <;> intro e he <;> simp [entriesN, he]

/-- `nodes_of` appends the nodes of the honest subtree, and returns its digest. -/
@[step] theorem nodes_of.spec (elements : Slice (alloc.vec.Vec Std.U8)) (p : Std.U64)
    (height : Std.U32) (first : Std.U64) (positions : alloc.vec.Vec Std.U64)
    (digests : alloc.vec.Vec D) (bound : height.val < 64)
    (inside : first.val + 2 ^ height.val ≤ elements.length)
    (room : positions.length + 2 ^ (height.val + 1) ≤ Usize.max)
    (room' : digests.length + 2 ^ (height.val + 1) ≤ Usize.max) :
    formal.environment.model.nodes_of H nodes p height elements first positions digests ⦃ r =>
      r.1 = treeN law (elemAt elements.val) p height.val first.val ∧
      r.2.1.val = positions.val ++ (entriesN law elements.val p height.val first.val).map Prod.fst ∧
      r.2.2.val = digests.val ++ (entriesN law elements.val p height.val first.val).map Prod.snd ⦄ := by
  unfold formal.environment.model.nodes_of
  split
  · have h0 : height.val = 0 := by scalar_tac
    have lt : first.val < elements.length := by
      simp [h0] at inside; omega
    have hi : (UScalar.cast UScalarTy.Usize first).val = first.val :=
      cast_usize_val elements first lt
    step*
    subst_vars
    simp [h0, entriesN, treeN, elemAt, List.getD_eq_getElem?_getD, lt, hi]
    simp only [hi] at digests2_post
    exact ⟨positions2_post, digests2_post⟩
  · step as ⟨ c, c_post ⟩
    rcases c with ⟨left, right⟩
    step as ⟨ i, i_post, i_post1 ⟩
    step as ⟨ half, half_post ⟩
    have hh : height.val = i.val + 1 := by omega
    have hp := pow_halves ‹1 ≤ _› (show i.val = height.val - 1 by omega)
    have hp2 : 2 ^ (height.val + 1) = 2 * 2 ^ height.val := by rw [Nat.pow_succ]; omega
    have hp3 : 2 ^ (i.val + 1) = 2 ^ height.val := by rw [← hh]
    have hlen := slice_length_le_u64 elements
    step as ⟨ r1, r1_1, r1_2, r1_3 ⟩
    rcases r1 with ⟨left1, positions2, digests2⟩
    step as ⟨ i1, i1_post ⟩
    have hl := entriesN_length law elements.val left i.val first.val
    have hlp : positions2.length = positions.length + (2 ^ (i.val + 1) - 1) := by
      have := congrArg List.length r1_2
      simp only [Slice.length, vec_length, List.length_append, List.length_map, hl] at this ⊢
      exact this
    have hld : digests2.length = digests.length + (2 ^ (i.val + 1) - 1) := by
      have := congrArg List.length r1_3
      simp only [Slice.length, vec_length, List.length_append, List.length_map, hl] at this ⊢
      exact this
    have hpos : 0 < 2 ^ height.val := Nat.two_pow_pos _
    step as ⟨ r2, r2_1, r2_2, r2_3 ⟩
    rcases r2 with ⟨right1, positions3, digests3⟩
    have hr := entriesN_length law elements.val right i.val i1.val
    have hrp : positions3.length = positions2.length + (2 ^ (i.val + 1) - 1) := by
      have := congrArg List.length r2_2
      simp only [Slice.length, vec_length, List.length_append, List.length_map, hr] at this ⊢
      exact this
    have hrd : digests3.length = digests2.length + (2 ^ (i.val + 1) - 1) := by
      have := congrArg List.length r2_3
      simp only [Slice.length, vec_length, List.length_append, List.length_map, hr] at this ⊢
      exact this
    step as ⟨ dg, dg_post ⟩
    step as ⟨ positions4, positions4_post ⟩
    step as ⟨ digests4, digests4_post ⟩
    have hc : childrenN law p (i.val + 1) = (left, right) := by
      rw [← hh, childrenN_eq, c_post]
    have hi1 : i1.val = first.val + 2 ^ i.val := by rw [i1_post, half_post]
    simp only at r1_1 r1_2 r1_3 r2_1 r2_2 r2_3
    rw [hi1] at r2_1 r2_2 r2_3
    rw [hh]
    simp only [entriesN, treeN, hc]
    refine ⟨?_, ?_, ?_⟩
    · rw [dg_post, r1_1, r2_1]
    · rw [positions4_post, r2_2, r1_2]; simp
    · rw [digests4_post, r2_3, r1_3, dg_post, r1_1, r2_1]; simp
termination_by height.val
decreasing_by all_goals omega

/-- `peak_nodes`, with room for one push per remaining peak. -/
theorem peak_nodes.aux (peaks : Slice element.Peak) (k : Std.Usize)
    (elements : Slice (alloc.vec.Vec Std.U8)) (positions : alloc.vec.Vec Std.U64)
    (digests list : alloc.vec.Vec D) (x n : Nat)
    (valid : ValidFrom (peaks.val.drop k.val) x n) (inside : n ≤ elements.length)
    (small : peaks.length ≤ 64)
    (room : positions.length + 2 * (n - x) ≤ Usize.max)
    (room' : digests.length + 2 * (n - x) ≤ Usize.max)
    (roomL : list.length + (peaks.length - k.val) ≤ Usize.max) :
    formal.environment.model.peak_nodes H nodes peaks k elements positions digests list ⦃ r =>
      r.1.val = positions.val ++ (peakEntriesN law elements.val (peaks.val.drop k.val)).map Prod.fst ∧
      r.2.1.val = digests.val ++ (peakEntriesN law elements.val (peaks.val.drop k.val)).map Prod.snd ∧
      r.2.2.val = list.val ++ (peaks.val.drop k.val).map (peakDigestN law elements.val) ⦄ := by
  unfold formal.environment.model.peak_nodes
  dsimp only
  split
  · have h1 : peaks.length ≤ k.val := by scalar_tac
    simp [List.drop_of_length_le (show peaks.val.length ≤ k.val from h1), peakEntriesN]
  · have hk' : k.val < peaks.length := by scalar_tac
    have hv := validFrom_head peaks.val k.val x n hk' valid
    have hle := validFrom_le _ _ _ hv.2.2.2
    obtain ⟨hstart, hh64, hmax, hrest⟩ := hv
    have hpow : 0 < 2 ^ peaks.val[k.val].height.val := Nat.two_pow_pos _
    have hp2 : 2 ^ (peaks.val[k.val].height.val + 1) = 2 * 2 ^ peaks.val[k.val].height.val := by
      rw [Nat.pow_succ]; omega
    have hroomP : positions.length + 2 ^ (peaks.val[k.val].height.val + 1) ≤ Usize.max := by
      omega
    have hroomD : digests.length + 2 ^ (peaks.val[k.val].height.val + 1) ≤ Usize.max := by
      omega
    have hins : peaks.val[k.val].start.val + 2 ^ peaks.val[k.val].height.val ≤ elements.length := by
      omega
    have hlen := entriesN_length law elements.val peaks.val[k.val].position
      peaks.val[k.val].height.val peaks.val[k.val].start.val
    step as ⟨ peak, peak_post ⟩
    subst peak_post
    step as ⟨ r, r1, r2, r3, r4, r5 ⟩
    have hl1 : r1.length = positions.length + (2 ^ (peaks.val[k.val].height.val + 1) - 1) := by
      have := congrArg List.length r4
      simp only [Slice.length, vec_length, List.length_append, List.length_map, hlen] at this ⊢
      exact this
    have hl2 : r2.length = digests.length + (2 ^ (peaks.val[k.val].height.val + 1) - 1) := by
      have := congrArg List.length r5
      simp only [Slice.length, vec_length, List.length_append, List.length_map, hlen] at this ⊢
      exact this
    have hk1 : k.val + 1 ≤ peaks.length := by omega
    have hroomL : list.length + 1 ≤ Usize.max := by omega
    step as ⟨ list1, list1_post ⟩
    step as ⟨ i1, i1_post ⟩
    have hl3 : list1.length = list.length + 1 := by
      rw [vec_length, vec_length, list1_post]; simp
    have hi1 : i1.val = k.val + 1 := by scalar_tac
    have hv1 : ValidFrom (peaks.val.drop i1.val) (x + 2 ^ peaks.val[k.val].height.val) n := by
      rw [hi1]; exact hrest
    have hk2 : i1.val ≤ peaks.length := by omega
    have hr1 : r1.length + 2 * (n - (x + 2 ^ peaks.val[k.val].height.val)) ≤ Usize.max := by
      omega
    have hr2 : r2.length + 2 * (n - (x + 2 ^ peaks.val[k.val].height.val)) ≤ Usize.max := by
      omega
    have hrL : list1.length + (peaks.length - i1.val) ≤ Usize.max := by omega
    step with peak_nodes.aux peaks i1 elements r1 r2 list1
      (x + 2 ^ peaks.val[k.val].height.val) n hv1 inside small hr1 hr2 hrL as ⟨ out1, out2, out3, out4 ⟩
    rw [hi1] at out2 out3 out4
    rw [List.drop_eq_getElem_cons hk']
    simp only [peakEntriesN, List.map_append, List.map_cons, peakDigestN]
    refine ⟨?_, ?_, ?_⟩
    · rw [out2, r4]; simp
    · rw [out3, r5]; simp
    · rw [out4, list1_post, r3]; simp [peakDigestN]
termination_by peaks.length - k.val
decreasing_by all_goals scalar_decr_tac

/-- `peak_nodes` appends the nodes of the peaks from `k` on, and their digests to `list`. -/
@[step] theorem peak_nodes.spec (peaks : Slice element.Peak) (k : Std.Usize)
    (elements : Slice (alloc.vec.Vec Std.U8)) (positions : alloc.vec.Vec Std.U64)
    (digests list : alloc.vec.Vec D) (x n : Nat)
    (valid : ValidFrom (peaks.val.drop k.val) x n) (inside : n ≤ elements.length)
    (hk : k.val ≤ peaks.length) (small : peaks.length ≤ 64)
    (room : positions.length + 2 * (n - x) ≤ Usize.max)
    (room' : digests.length + 2 * (n - x) ≤ Usize.max)
    (roomL : list.length + 64 ≤ Usize.max) :
    formal.environment.model.peak_nodes H nodes peaks k elements positions digests list ⦃ r =>
      r.1.val = positions.val ++ (peakEntriesN law elements.val (peaks.val.drop k.val)).map Prod.fst ∧
      r.2.1.val = digests.val ++ (peakEntriesN law elements.val (peaks.val.drop k.val)).map Prod.snd ∧
      r.2.2.val = list.val ++ (peaks.val.drop k.val).map (peakDigestN law elements.val) ⦄ := by
  exact peak_nodes.aux law peaks k elements positions digests list x n valid inside small room
    room' (by omega)

end commonware_verification_merkle.formal
