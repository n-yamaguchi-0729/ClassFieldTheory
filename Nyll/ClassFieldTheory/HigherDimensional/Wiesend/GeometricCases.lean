/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricSequence
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ProperClasses
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveComparison
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Projective

/-! # The geometric sequence for curves and projective varieties -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (z : Spec (.of Ω) ⟶ X)

/-- No condition on ramification at infinity is imposed on the covering
theory of a smooth curve. -/
theorem curve_geometricSequence [IsCurve k p] [SmoothOfRelativeDimension 1 p] :
    GeometricSequence p z := by
  apply geometricSequence_of_compact
  · intro a b h
    apply (curveEquiv p).injective
    apply injective_curveArtin p z
    rwa [curveEquiv_reciprocity, curveEquiv_reciprocity]
  · have he : ((degree p).ker : Set (Classes p)) =
        (curveEquiv p).symm '' ((curveDegree p).ker : Set (CurveClasses p)) := by
      ext x
      constructor
      · intro hx
        exact ⟨curveEquiv p x, (curveEquiv_degree p x).trans hx,
          (curveEquiv p).symm_apply_apply x⟩
      · rintro ⟨x, hx, rfl⟩
        rw [SetLike.mem_coe, AddMonoidHom.mem_ker, ← curveEquiv_degree,
          ContinuousAddEquiv.apply_symm_apply]
        exact hx
    rw [he]
    exact (isCompact_curveDegree_ker p).image (curveEquiv p).symm.continuous

/-- The geometric sequence on the Wiesend group in every projective
dimension, including a finite extension of the base field. -/
theorem projective_geometricSequence [IsIntegral X] [IsProper p] [Smooth p]
    (hp : IsProjectiveMorphism p) : GeometricSequence p z := by
  have h := isClassFieldTheory_integral p hp z
  apply geometricSequence_of_compact
  · intro a b hab
    apply (properEquiv p).injective
    apply h.injective
    rwa [properEquiv_reciprocity, properEquiv_reciprocity]
  · have := h.finite
    have hf : Set.Finite ((ChowZero.degree p).ker : Set (ChowZero p)) := Set.toFinite _
    apply Set.Finite.isCompact
    apply (hf.image (properEquiv p).symm).subset
    intro x hx
    exact ⟨properEquiv p x, (properEquiv_degree p x).trans hx,
      (properEquiv p).symm_apply_apply x⟩

end HigherDimensionalClassFieldTheory.Wiesend
