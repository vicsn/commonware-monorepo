module

public import CommonwareMerkle.MultiSort

/-! # `sort_nodes`

The extracted `sort_nodes` in `storage/src/merkle/formal/environment/model.rs` places each pair of a list of nodes
into a list of positions and a list of digests. Whatever place it picks, no pair is lost and the pairs stay together; the
claim checks at run time that the result ascends. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.formal
open formal_hash (bytes_eq same)
open claims.terms environment.model

variable {D : Type _}

theorem zip_insertIdx_eq {α β : Type _} (ps : List α) (ds : List β) (p : α) (d : β)
    (h : ps.length = ds.length) (k : Nat) (hk : k ≤ ps.length) :
    (ps.insertIdx k p).zip (ds.insertIdx k d) = (ps.zip ds).insertIdx k (p, d) := by
  induction ps generalizing ds k with
  | nil =>
    cases ds with
    | nil => simp at hk; subst hk; simp
    | cons _ _ => simp at h
  | cons a rest ih =>
    cases ds with
    | nil => simp at h
    | cons b bs =>
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.insertIdx_succ_cons, List.zip_cons_cons]
        simp at h hk
        rw [ih bs h k (by omega)]

theorem zip_push_eq {α β : Type _} (ps : List α) (ds : List β) (p : α) (d : β)
    (h : ps.length = ds.length) :
    (ps ++ [p]).zip (ds ++ [d]) = ps.zip ds ++ [(p, d)] := by
  rw [List.zip_append h]; rfl

theorem mem_zip_insert {α β : Type _} (ps : List α) (ds : List β) (p : α) (d : β)
    (h : ps.length = ds.length) (k : Nat) (hk : k ≤ ps.length) (e : α × β)
    (he : e = (p, d) ∨ e ∈ ps.zip ds) : e ∈ (ps.insertIdx k p).zip (ds.insertIdx k d) := by
  rw [zip_insertIdx_eq ps ds p d h k hk, List.mem_insertIdx (by simp [List.length_zip]; omega)]
  exact he

theorem mem_zip_push {α β : Type _} (ps : List α) (ds : List β) (p : α) (d : β)
    (h : ps.length = ds.length) (e : α × β)
    (he : e = (p, d) ∨ e ∈ ps.zip ds) : e ∈ (ps ++ [p]).zip (ds ++ [d]) := by
  rw [zip_push_eq ps ds p d h]
  simp only [List.mem_append, List.mem_singleton]
  tauto

/-- The same statement with a room bound that the recursion preserves. -/
@[local step] theorem sort_nodes.aux (C : core.marker.Copy D) (nodes : Slice (Std.U64 × D))
    (i : Std.Usize) (out_positions : alloc.vec.Vec Std.U64)
    (out_digests : alloc.vec.Vec D) (hlen : out_positions.length = out_digests.length)
    (room : out_positions.length + (nodes.length - i.val) ≤ Usize.max) :
    formal.environment.model.sort_nodes C nodes i out_positions out_digests ⦃ r =>
      r.1.length = r.2.length ∧
      (∀ e ∈ out_positions.val.zip out_digests.val, e ∈ r.1.val.zip r.2.val) ∧
      (∀ e ∈ nodes.val.drop i.val, e ∈ r.1.val.zip r.2.val) ⦄ := by
  unfold formal.environment.model.sort_nodes
  step*
  · refine ⟨hlen, fun e he => he, ?_⟩
    intro e he
    rw [List.drop_of_length_le (l := nodes.val) (by scalar_tac)] at he
    simp at he
  have hl : out_positions.val.length = out_digests.val.length := hlen
  have room' : out_positions.val.length + (nodes.val.length - i.val) ≤ Usize.max := room
  have hiN : i.val < nodes.val.length := by scalar_tac
  rcases p with ⟨position, digest⟩
  have hmem : ∀ e ∈ nodes.val.drop i.val,
      e = (position, digest) ∨ e ∈ nodes.val.drop (i.val + 1) := by
    intro e he
    rw [List.drop_eq_getElem_cons hiN, List.mem_cons, ← p_post] at he
    exact he
  step*
  by_cases h1 : «at» ≥ out_positions.len
  · rw [if_pos h1]
    step*
    all_goals have hxp : _ = out_positions.val ++ [position] := ‹_›
    · rw [vec_length, vec_length, hxp, x_post]
      simp [hl]
    · rw [vec_length, hxp, i4_post]
      simp only [List.length_append, List.length_singleton, Slice.length]
      omega
    · refine ⟨r_post, ?_, ?_⟩
      · intro e he
        apply r_post1
        rw [hxp, x_post]
        exact mem_zip_push _ _ _ _ hl e (Or.inr he)
      · intro e he
        rcases hmem e he with h | h
        · apply r_post1
          rw [hxp, x_post]
          exact mem_zip_push _ _ _ _ hl e (Or.inl h)
        · apply r_post2
          rw [i4_post]
          exact h
  · rw [if_neg h1]
    have h2 : ¬ «at» ≥ out_digests.len := by
      simp [alloc.vec.Vec.len, alloc.vec.Vec.length] at h1 ⊢
      scalar_tac
    rw [if_neg h2]
    have hk : «at».val < out_positions.val.length := by
      have : ¬ «at».val ≥ out_positions.val.length := by simpa [alloc.vec.Vec.len] using h1
      omega
    have hk' : «at».val ≤ out_positions.val.length := by omega
    step*
    all_goals have hxp : _ = out_positions.val.insertIdx «at».val position := ‹_›
    · rw [vec_length, vec_length, hxp, x_post, List.length_insertIdx_of_le_length (by omega),
        List.length_insertIdx_of_le_length (by omega), hl]
    · rw [vec_length, hxp, i4_post, List.length_insertIdx_of_le_length (by omega)]
      simp only [Slice.length]
      omega
    · refine ⟨r_post, ?_, ?_⟩
      · intro e he
        apply r_post1
        rw [hxp, x_post]
        exact mem_zip_insert _ _ _ _ hl _ hk' e (Or.inr he)
      · intro e he
        rcases hmem e he with h | h
        · apply r_post1
          rw [hxp, x_post]
          exact mem_zip_insert _ _ _ _ hl _ hk' e (Or.inl h)
        · apply r_post2
          rw [i4_post]
          exact h
termination_by nodes.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- `sort_nodes` keeps the pairs of `out` and adds the pairs of `nodes[i..]`. -/
@[step] theorem sort_nodes.spec (C : core.marker.Copy D) (nodes : Slice (Std.U64 × D))
    (i : Std.Usize) (out_positions : alloc.vec.Vec Std.U64)
    (out_digests : alloc.vec.Vec D) (hlen : out_positions.length = out_digests.length)
    (room : out_positions.length + nodes.length ≤ Usize.max) :
    formal.environment.model.sort_nodes C nodes i out_positions out_digests ⦃ r =>
      r.1.length = r.2.length ∧
      (∀ e ∈ out_positions.val.zip out_digests.val, e ∈ r.1.val.zip r.2.val) ∧
      (∀ e ∈ nodes.val.drop i.val, e ∈ r.1.val.zip r.2.val) ⦄ :=
  sort_nodes.aux C nodes i out_positions out_digests hlen (by omega)

end commonware_verification_merkle.formal
