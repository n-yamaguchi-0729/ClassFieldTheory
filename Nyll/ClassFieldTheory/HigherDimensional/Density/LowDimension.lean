/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Spectrum
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Transfer
public import Nyll.ClassFieldTheory.HigherDimensional.Curves.ClassFieldTheory
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralPoint
public import Nyll.SchemeTheory.Cycles.Zero.Composition
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-! # Unramified class field theory in dimensions zero and one -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (z : Spec (.of Ω) ⟶ X)

/-- Geometric integrality identifies the zero-dimensional case with the base. -/
theorem isClassFieldTheory_of_dim_zero [GeometricallyIntegral p]
    (h : topologicalKrullDim X ≤ 0) : IsClassFieldTheory p z := by
  have := GeometricallyIntegral.isIso_of_topologicalKrullDim_le_zero p h
  exact (isClassFieldTheory_spec (z ≫ p)).of_push_surjective (inv p) (IsIso.inv_hom_id p)
    (ChowZero.push_rightInverse (𝟙 _) p (inv p) p (IsIso.inv_hom_id p)
      (IsIso.hom_inv_id p)).surjective
    (abelianFundamentalGroupHom_bijective _ _ _)

/-- For a smooth proper integral scheme of dimension one the comparison
with unramified function field theory applies directly. -/
theorem isClassFieldTheory_of_dim_one [Smooth p] (h : topologicalKrullDim X = 1) :
    IsClassFieldTheory p z := by
  have : IsCurve k p := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := h }
  have : SmoothOfRelativeDimension 1 p := smoothOfRelativeDimension_one_of_isCurve k p
  exact Curves.isClassFieldTheory p z

end HigherDimensionalClassFieldTheory
