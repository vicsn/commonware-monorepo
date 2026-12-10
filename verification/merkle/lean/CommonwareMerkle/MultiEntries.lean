module

public import CommonwareMerkle.MultiRebuild

/-! # The honest list of nodes

The nodes of the honest structure, each with its position and honest digest, as lists.
Checked; nothing here is trusted.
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
noncomputable def entriesN (el : Nat → Slice Std.U8) :
    Std.U64 → Nat → Nat → List (Std.U64 × D)
  | p, 0, f => [(p, treeN law el p 0 f)]
  | p, n + 1, f =>
    entriesN el (childrenN law p (n + 1)).1 n f ++
      entriesN el (childrenN law p (n + 1)).2 n (f + 2 ^ n) ++
      [(p, treeN law el p (n + 1) f)]

omit law in
/-- The honest digest of a peak. -/
noncomputable def peakDigestN (law : Lawful H A nodes) (el : Nat → Slice Std.U8)
    (pk : element.Peak) : D :=
  treeN law el pk.position pk.height.val pk.start.val

/-- The nodes of the peaks, oldest first. -/
noncomputable def peakEntriesN (el : Nat → Slice Std.U8) :
    List element.Peak → List (Std.U64 × D)
  | [] => []
  | pk :: rest =>
    entriesN law el pk.position pk.height.val pk.start.val ++ peakEntriesN el rest

theorem entriesN_length (el : Nat → Slice Std.U8) (p : Std.U64) (n f : Nat) :
    (entriesN law el p n f).length = 2 ^ (n + 1) - 1 := by
  induction n generalizing p f with
  | zero => simp [entriesN]
  | succ n ih =>
    simp only [entriesN, List.length_append, ih, List.length_singleton]
    have : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
    have h2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
    omega

/-- The tree's root is the last node listed. -/
theorem entriesN_mem_root (el : Nat → Slice Std.U8) (p : Std.U64) (n f : Nat) :
    (p, treeN law el p n f) ∈ entriesN law el p n f := by
  cases n with
  | zero => simp [entriesN, treeN]
  | succ n => simp [entriesN, treeN]

/-- The nodes of a child are among the nodes of its parent. -/
theorem entriesN_children (el : Nat → Slice Std.U8) (p : Std.U64) (n f : Nat) :
    (∀ e ∈ entriesN law el (childrenN law p (n + 1)).1 n f, e ∈ entriesN law el p (n + 1) f) ∧
    (∀ e ∈ entriesN law el (childrenN law p (n + 1)).2 n (f + 2 ^ n),
      e ∈ entriesN law el p (n + 1) f) := by
  constructor <;> intro e he <;> simp [entriesN, he]

end commonware_verification_merkle.formal
