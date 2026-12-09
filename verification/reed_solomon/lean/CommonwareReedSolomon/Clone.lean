module
public import CommonwareReedSolomon.Gen.Funs
public import CommonwareVerification.Result

/-! # Cloning a vector of copyable values returns it

The claims copy the vectors of their inputs with `clone` before handing them to production,
which takes them by value. These lemmas remove the copy from the extracted claims. Checked;
nothing here is trusted.
-/

namespace commonware_verification_reed_solomon.clone
open Aeneas Aeneas.Std
@[expose] public section

theorem vec_clone_eq {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = .ok x)
    (v : alloc.vec.Vec T) : alloc.vec.CloneVec.clone inst v = .ok v := by
  apply CommonwareVerification.ok_of_spec
  unfold alloc.vec.CloneVec.clone
  apply WP.spec_bind (Slice.clone_spec (fun x _ => h x))
  intro s hs
  simp [← hs]

/-- A clone of a vector of `u16` is the vector. -/
@[simp] theorem vec_clone_u16 (v : alloc.vec.Vec Std.U16) :
    alloc.vec.CloneVec.clone core.clone.CloneU16 v = .ok v :=
  vec_clone_eq _ (fun _ => rfl) v

/-- A clone of a vector of `bool` is the vector. -/
@[simp] theorem vec_clone_bool (v : alloc.vec.Vec Bool) :
    alloc.vec.CloneVec.clone core.clone.CloneBool v = .ok v :=
  vec_clone_eq _ (fun _ => rfl) v

/-- Running a program on a clone of a vector of `u16` runs it on the vector. -/
@[simp] theorem bind_vec_clone_u16 {β : Type} (v : alloc.vec.Vec Std.U16)
    (f : alloc.vec.Vec Std.U16 → Result β) :
    (do let w ← alloc.vec.CloneVec.clone core.clone.CloneU16 v; f w) = f v := by
  rw [vec_clone_u16, bind_ok]

/-- Running a program on a clone of a vector of `bool` runs it on the vector. -/
@[simp] theorem bind_vec_clone_bool {β : Type} (v : alloc.vec.Vec Bool)
    (f : alloc.vec.Vec Bool → Result β) :
    (do let w ← alloc.vec.CloneVec.clone core.clone.CloneBool v; f w) = f v := by
  rw [vec_clone_bool, bind_ok]

end
end commonware_verification_reed_solomon.clone
