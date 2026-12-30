/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.Construction.NormalCurve
public import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.NormalizationOverField
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension

/-! # The smooth proper normalization of an integral curve -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

attribute [local instance] IsVariety.toIsIntegral in
/-- Over a perfect field the normalization of a proper integral curve is
a smooth proper integral curve, finite and birational over the original curve. -/
theorem smooth_normalization_of_isCurve {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsCurve k p] [IsProper p] :
    let ν := normalizationOverField k p
    IsFinite ν ∧ IsDominant ν ∧ IsBirational ν ∧ IsCurve k (ν ≫ p) ∧
      IsProper (ν ≫ p) ∧ SmoothOfRelativeDimension 1 (ν ≫ p) := by
  intro ν
  let Y := normalizationSchemeOverField k p
  have hf : IsFinite ν := isFinite_normalizationOverField k p
  have hd : IsDominant ν := isDominant_normalizationOverField k p
  have hcomp := finite_irreducibleComponents_of_locallyOfFiniteType k p
  have : IsNormal Y := Scheme.isNormal_normalizationScheme X hcomp
  have hdim : topologicalKrullDim Y = 1 :=
    (topologicalKrullDim_eq_of_isIntegralHom_of_surjective ν).trans
      (IsCurve.topologicalKrullDim_eq_one (k := k) (f := p))
  have hc : IsCurve k (ν ≫ p) :=
    { toIsVariety := isVariety_normalizationOverField k p
      topologicalKrullDim_eq_one := hdim }
  exact ⟨hf, hd, Scheme.isBirational_normalization X hcomp, hc,
    isProper_normalizationOverField_comp k p, smooth_curve_of_normal (ν ≫ p) hdim⟩

end AlgebraicGeometry
