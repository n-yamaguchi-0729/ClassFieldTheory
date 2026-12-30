/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.Basic
public import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # Pushforward of zero-cycles over Jacobson bases -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- A locally finite type morphism into a Jacobson scheme sends closed points
to closed points. -/
def Scheme.Hom.onClosedPoints (f : X ⟶ Y) [JacobsonSpace Y] [LocallyOfFiniteType f]
    (x : closedPoints X) : closedPoints Y :=
  ⟨f x.val, f.closedPoints_subset_preimage_closedPoints x.property⟩

namespace ZeroCycle

variable (f : X ⟶ Y) [JacobsonSpace Y] [LocallyOfFiniteType f]

/-- Push forward with residue degrees as multiplicities. This operation on cycles
is defined before imposing rational equivalence. -/
def push : ZeroCycle X →+ ZeroCycle Y :=
  lift fun x ↦ f.residueDegree x.val • point (f.onClosedPoints x)

@[simp]
theorem push_point (x : closedPoints X) :
    push f (point x) = f.residueDegree x.val • point (f.onClosedPoints x) :=
  lift_point _ x

@[simp]
theorem push_id : push (𝟙 Y) = AddMonoidHom.id (ZeroCycle Y) := by
  apply hom_ext
  intro y
  rw [push_point, Scheme.Hom.residueDegree_id, one_smul]
  rfl

/-- Pushing a cycle through a tower in one or two steps gives the same cycle. -/
theorem push_comp (g : Y ⟶ Z) [JacobsonSpace Z] [LocallyOfFiniteType g] :
    push (f ≫ g) = (push g).comp (push f) := by
  apply hom_ext
  intro x
  rw [AddMonoidHom.comp_apply, push_point, push_point, map_nsmul, push_point,
    residueDegree_comp, smul_smul, Nat.mul_comm]
  rfl

end ZeroCycle

end AlgebraicGeometry
