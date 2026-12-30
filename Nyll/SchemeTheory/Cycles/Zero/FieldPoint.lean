/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.Degree
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.ResidueTrdeg

/-! # Zero-cycles associated to field-valued points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.ZeroCycle

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- The multiplicity-one cycle of the unique point of a field spectrum. -/
def spectrumPoint (k : Type u) [Field k] : ZeroCycle (Spec (.of k)) :=
  point ⟨IsLocalRing.closedPoint k, IsLocalRing.isClosed_singleton_closedPoint k⟩

variable [JacobsonSpace X] (x : Spec (.of k) ⟶ X) [LocallyOfFiniteType x]

/-- Regard a field-valued point as a zero-cycle with its residual multiplicity. -/
def fieldPoint : ZeroCycle X := push x (spectrumPoint k)

/-- Applying a morphism to the point agrees with pushing its cycle forward. -/
theorem fieldPoint_comp (f : X ⟶ Y) [JacobsonSpace Y] [LocallyOfFiniteType f] :
    fieldPoint (x ≫ f) = push f (fieldPoint x) := by
  rw [fieldPoint, push_comp]
  rfl

/-- A point over its own residue field contributes with multiplicity one. -/
theorem fieldPoint_fromSpecResidueField (a : closedPoints X) :
    let _ : IsClosedImmersion (X.fromSpecResidueField a.val) :=
      isClosed_singleton_iff_isClosedImmersion.mp a.property
    fieldPoint (k := X.residueField a.val) (X.fromSpecResidueField a.val) = point a := by
  intro h
  rw [fieldPoint, spectrumPoint, push_point, residueDegree_eq_one_of_isPreimmersion, one_smul]
  exact congrArg point (Subtype.ext (Scheme.fromSpecResidueField_apply _ _))

/-- The degree of a rational point is one. -/
theorem degree_fieldPoint (p : X ⟶ Spec (.of k)) (h : x ≫ p = 𝟙 _) :
    degree p (fieldPoint x) = 1 := by
  rw [fieldPoint, ← AddMonoidHom.comp_apply, degree_push, h, spectrumPoint, degree_point,
    Scheme.Hom.residueDegree_id, Int.natCast_one]

end AlgebraicGeometry.ZeroCycle
