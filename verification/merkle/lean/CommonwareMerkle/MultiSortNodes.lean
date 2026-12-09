module

public import CommonwareMerkle.MultiSort

/-! # `sort_nodes`

The extracted `sort_nodes` in `storage/src/merkle/formal/environment/model.rs` places each pair of a list of nodes
into a second list. Whatever place it picks, no pair is lost and the pairs stay together; the
claim checks at run time that the result ascends. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_verification_merkle.formal
open formal_hash (bytes_eq bytes_eq_loop same)
open claims.terms environment.model environment.harness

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

theorem drop_zip_cases {α β : Type _} (P : List α) (Q : List β) (i : Nat) (hP : i < P.length)
    (hQ : i < Q.length) (e : α × β) (he : e ∈ (P.drop i).zip (Q.drop i)) :
    e = (P[i], Q[i]) ∨ e ∈ (P.drop (i + 1)).zip (Q.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hP, List.drop_eq_getElem_cons hQ, List.zip_cons_cons,
    List.mem_cons] at he
  exact he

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
@[local step] theorem sort_nodes.aux (C : core.marker.Copy D) (positions : Slice Std.U64)
    (digests : Slice D) (i : Std.Usize) (out_positions : alloc.vec.Vec Std.U64)
    (out_digests : alloc.vec.Vec D) (hlen : out_positions.length = out_digests.length)
    (room : out_positions.length + (positions.length - i.val) ≤ Usize.max) :
    formal.environment.model.sort_nodes C positions digests i out_positions out_digests ⦃ r =>
      r.1.length = r.2.length ∧
      (∀ e ∈ out_positions.val.zip out_digests.val, e ∈ r.1.val.zip r.2.val) ∧
      (∀ e ∈ (positions.val.drop i.val).zip (digests.val.drop i.val),
        e ∈ r.1.val.zip r.2.val) ⦄ := by
  unfold formal.environment.model.sort_nodes
  step*
  · refine ⟨hlen, fun e he => he, ?_⟩
    intro e he
    rw [List.drop_of_length_le (l := positions.val) (by scalar_tac)] at he
    simp at he
  · refine ⟨hlen, fun e he => he, ?_⟩
    intro e he
    rw [List.drop_of_length_le (l := digests.val) (by scalar_tac)] at he
    simp at he
  have hl : out_positions.val.length = out_digests.val.length := hlen
  have room' : out_positions.val.length + (positions.val.length - i.val) ≤ Usize.max := room
  have hiP : i.val < positions.val.length := by scalar_tac
  have hiD : i.val < digests.val.length := by scalar_tac
  by_cases h1 : «at» ≥ out_positions.len
  · rw [if_pos h1]
    step*
    · rename_i xp s1 hxp t s2 ht xd
      show xp.val.length = x.val.length
      rw [hxp, x_post]
      simp [hl]
    · rename_i xp s1 hxp t s2 ht xd
      show xp.val.length + (positions.val.length - _) ≤ Usize.max
      rw [hxp, i5_post]
      simp
      omega
    · rename_i xp s1 hxp t s2 ht sxd s4
      refine ⟨r_post, ?_, ?_⟩
      · intro e he
        apply r_post1
        rw [hxp, x_post]
        exact mem_zip_push _ _ _ _ hl e (Or.inr he)
      · intro e he
        rcases drop_zip_cases _ _ _ hiP hiD e he with h | h
        · apply r_post1
          rw [hxp, x_post]
          refine mem_zip_push _ _ _ _ hl e (Or.inl ?_)
          rw [h, position_post, ht]
        · apply r_post2
          rw [i5_post]
          exact h
  · rw [if_neg h1]
    have h2 : ¬ «at» ≥ out_digests.len := by
      simp [alloc.vec.Vec.len, alloc.vec.Vec.length] at h1 ⊢
      scalar_tac
    rw [if_neg h2]
    have hk : «at».val < out_positions.val.length := by
      have : ¬ «at».val ≥ out_positions.val.length := by simpa [alloc.vec.Vec.len] using h1
      omega
    step*
    · rename_i xp s1 hxp t s2 ht xd
      show xp.val.length = x.val.length
      rw [hxp, x_post, List.length_insertIdx_of_le_length (by omega),
        List.length_insertIdx_of_le_length (by omega), hl]
    · rename_i xp s1 hxp t s2 ht xd
      show xp.val.length + (positions.val.length - _) ≤ Usize.max
      rw [hxp, i5_post, List.length_insertIdx_of_le_length (by omega)]
      omega
    · rename_i xp s1 hxp t s2 ht sxd s4
      have hk' : «at».val ≤ out_positions.val.length := by omega
      refine ⟨r_post, ?_, ?_⟩
      · intro e he
        apply r_post1
        rw [hxp, x_post]
        exact mem_zip_insert _ _ _ _ hl _ hk' e (Or.inr he)
      · intro e he
        rcases drop_zip_cases _ _ _ hiP hiD e he with h | h
        · apply r_post1
          rw [hxp, x_post]
          refine mem_zip_insert _ _ _ _ hl _ hk' e (Or.inl ?_)
          rw [h, position_post, ht]
        · apply r_post2
          rw [i5_post]
          exact h
termination_by positions.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- `sort_nodes` keeps the pairs of `out` and adds the pairs of `positions[i..]`. -/
@[step] theorem sort_nodes.spec (C : core.marker.Copy D) (positions : Slice Std.U64)
    (digests : Slice D) (i : Std.Usize) (out_positions : alloc.vec.Vec Std.U64)
    (out_digests : alloc.vec.Vec D) (hlen : out_positions.length = out_digests.length)
    (room : out_positions.length + positions.length ≤ Usize.max) :
    formal.environment.model.sort_nodes C positions digests i out_positions out_digests ⦃ r =>
      r.1.length = r.2.length ∧
      (∀ e ∈ out_positions.val.zip out_digests.val, e ∈ r.1.val.zip r.2.val) ∧
      (∀ e ∈ (positions.val.drop i.val).zip (digests.val.drop i.val),
        e ∈ r.1.val.zip r.2.val) ⦄ :=
  sort_nodes.aux C positions digests i out_positions out_digests hlen (by omega)

end commonware_verification_merkle.formal
