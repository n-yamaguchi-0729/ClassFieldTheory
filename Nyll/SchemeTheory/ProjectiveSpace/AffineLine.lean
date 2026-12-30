/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.REquivalence
public import Nyll.SchemeTheory.Morphisms.ExtendFromCurve
public import Nyll.SchemeTheory.ProjectiveSpace.ProjectiveLineRatFuncCoordinate
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-! # Closing up an affine line inside a proper variety -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ProjSpace

variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y]
    (q : Y ⟶ Spec (.of k)) [IsProper q]

attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj

/-- The values at two rational parameters of an affine line in a proper
variety are directly R-equivalent. The line need not be an immersion. -/
theorem rEquivalent_of_affineLine (m : Spec (.of (Polynomial k)) ⟶ Y)
    (hm : m ≫ q = Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))
    (a b : k) :
    REquivalent q (Spec.map (CommRingCat.ofHom (Polynomial.aeval a).toRingHom) ≫ m)
      (Spec.map (CommRingCat.ofHom (Polynomial.aeval b).toRingHom) ≫ m) := by
  let P := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)
  have : IsProperVariety k q := { toIsIntegral := inferInstance }
  have : SmoothOfRelativeDimension 1 (π k 1) := projectiveLine_smoothOfRelativeDimension k
  have : IsCurve k (π k 1) :=
    { toIsIntegral := inferInstance
      topologicalKrullDim_eq_one := topologicalKrullDim_eq_of_smoothOfRelativeDimension (π k 1) 1 }
  have : Smooth (π k 1) := SmoothOfRelativeDimension.smooth 1 _
  have : IsNormalIntegral P := Smooth.isNormalIntegral_of_isIntegral (π k 1)
  have : IsNormal P := IsNormalIntegral.isNormal P
  let j := projectiveLinePolynomialChart k
  obtain ⟨g, hg, rfl⟩ := extend_from_open_curve (π k 1) q j m
    (hm.trans (projectiveLinePolynomialChart_comp_π k).symm)
  let u (r : k) := Spec.map (CommRingCat.ofHom (Polynomial.aeval r).toRingHom) ≫ j
  have hu (r : k) : u r ≫ π k 1 = 𝟙 _ := by
    have e : (Polynomial.aeval r).toRingHom.comp (algebraMap k (Polynomial k)) =
        RingHom.id k := RingHom.ext (Polynomial.aeval r).commutes
    change (_ ≫ projectiveLinePolynomialChart k) ≫ _ = _
    rw [Category.assoc, projectiveLinePolynomialChart_comp_π, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, e]
    exact Spec.map_id _
  rw [← Category.assoc, ← Category.assoc _ j g]
  exact .line g (𝟙 _) (hg.trans (Category.comp_id _).symm) (u a) (u b) (hu a) (hu b)

end AlgebraicGeometry.ProjSpace
