/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.SmoothCurveChart
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.MvPolynomialChart
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteOverDenseOpen
public import Nyll.SchemeTheory.FiniteEtale.Basic
import Nyll.SchemeTheory.Morphisms.SmoothDimensionCharts
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-! # A dense open finite étale over an open of projective space -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]

/-- Étale projective coordinates on an affine neighbourhood of a specified point. -/
theorem exists_etale_projective_chart (p : X ⟶ Spec (.of k))
    [Smooth p] (hd : 0 < topologicalKrullDim X) (x : X) :
    ∃ (P : Scheme.{u}) (r : P ⟶ Spec (.of k)) (A : Scheme.{u})
      (j : A ⟶ X) (g : A ⟶ P), IsIntegral P ∧ Smooth r ∧ IsProjectiveMorphism r ∧
      0 < topologicalKrullDim P ∧ IsAffine A ∧ IsIntegral A ∧
      IsOpenImmersion j ∧ Etale g ∧ g ≫ r = j ≫ p ∧ x ∈ Set.range j := by
  obtain ⟨n, hn⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace p
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension p n] at hd
  obtain ⟨A, j, i, _, _, _, _, hi, hx⟩ :=
    exists_smooth_affine_chart p n x
  let P := projectiveSpaceOverRing n (.of k)
  let r := P ↘ Spec (.of k)
  let g := i ≫ mvPolynomialChart k n
  have : Etale g := inferInstanceAs (Etale (i ≫ mvPolynomialChart k n))
  have : Smooth r := projectiveSpaceOver.smooth n (Spec (.of k))
  have hg : g ≫ r = j ≫ p := by
    unfold g r P
    rw [Category.assoc, mvPolynomialChart_over, hi]
  refine ⟨P, r, A, j, g, projectiveSpaceOverRing.isIntegral k n, inferInstance,
    isProjectiveMorphism_projectiveSpaceOver n _, ?_, inferInstance, inferInstance,
    inferInstance, inferInstance, hg, hx⟩
  rwa [topologicalKrullDim_projectiveSpaceOverRing]

/-- After restricting to nonempty opens in the source and in projective
space, a smooth integral scheme admits a finite étale coordinate map.
No extension of the ground field is needed. -/
theorem exists_finite_etale_over_projective_open (p : X ⟶ Spec (.of k))
    [Smooth p] (hd : 0 < topologicalKrullDim X) :
    ∃ (P : Scheme.{u}) (r : P ⟶ Spec (.of k)) (U : P.Opens) (Y : Scheme.{u})
      (j : Y ⟶ X) (f : Y ⟶ U.toScheme), IsIntegral P ∧ Smooth r ∧ IsProjectiveMorphism r ∧
      0 < topologicalKrullDim P ∧ IsIntegral U.toScheme ∧ IsIntegral Y ∧
      IsOpenImmersion j ∧ IsFiniteEtale f ∧ f ≫ U.ι ≫ r = j ≫ p := by
  obtain ⟨P, r, A, j, g, _, _, hr, hdP, _, _, _, _, hg, _⟩ :=
    exists_etale_projective_chart p hd (Classical.arbitrary X)
  have := LocallyOfFiniteType.isLocallyNoetherian (j ≫ p)
  have : IsNoetherian A := ⟨⟩
  obtain ⟨U, hU, hfin⟩ := exists_dense_open_isFinite_of_quasiFinite g
  obtain ⟨_, ha, ⟨a, rfl⟩⟩ := hU.exists_mem_open g.isOpenMap.isOpen_range (Set.range_nonempty g)
  have : Nonempty U.toScheme := ⟨⟨g a, ha⟩⟩
  have : Nonempty (g ⁻¹ᵁ U).toScheme := ⟨⟨a, ha⟩⟩
  refine ⟨P, r, U, _, (g ⁻¹ᵁ U).ι ≫ j, g ∣_ U, inferInstance, inferInstance,
    hr, hdP, isIntegral_of_isOpenImmersion U.ι,
    isIntegral_of_isOpenImmersion (g ⁻¹ᵁ U).ι, inferInstance, ⟨⟩, ?_⟩
  rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hg, Category.assoc]

end AlgebraicGeometry
