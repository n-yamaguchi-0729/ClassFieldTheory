/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.FiniteFieldClass
public import Nyll.AlgebraicCurves.Models.ZeroCycles.IntrinsicPush

/-! # Transport of finite-field-valued points -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ChowZero

variable {k L E : Type u} [Field k] [Field L] [Field E] [Finite E] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of L)) [IsProper q] (p : X ⟶ Spec (.of k)) [IsProper p]
    (f : Y ⟶ X) [IsProper f]

/-- Composition of a field-valued point with a proper map realizes
pushforward on the Chow group, including the residual multiplicities. -/
theorem intrinsicPush_fieldPoint (y : Spec (.of E) ⟶ Y) :
    intrinsicPush q p f (fieldPoint q y) = fieldPoint p (y ≫ f) := by
  have := LocallyOfFiniteType.jacobsonSpace q
  have := LocallyOfFiniteType.jacobsonSpace p
  have := isFinite_fieldPoint q y
  simp only [fieldPoint]
  rw [intrinsicPush_classOf, ZeroCycle.fieldPoint_comp]

end AlgebraicGeometry.ChowZero
