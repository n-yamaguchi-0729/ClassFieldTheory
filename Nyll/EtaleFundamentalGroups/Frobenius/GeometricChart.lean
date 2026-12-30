/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricFactor
public import Nyll.SchemeTheory.Morphisms.SmoothCurveChart
public import Nyll.SchemeTheory.Morphisms.FiniteEtaleCurveComponent
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
import Nyll.SchemeTheory.Morphisms.SmoothDimensionCharts
import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.CancelEtale
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal

/-! # Open charts in geometrically integral curves over a smooth base -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace EtaleFundamentalGroups

namespace AlgebraicGeometry.FiniteEtale

variable {k : Type u} [Field k] {X Y W : Scheme.{u}}

private theorem dimension_one_over_etale [ConnectedSpace X] (f : X ⟶ Y) (g : Y ⟶ W)
    [Etale g] [SmoothOfRelativeDimension 1 (f ≫ g)] : SmoothOfRelativeDimension 1 f := by
  have : Smooth (f ≫ g) := SmoothOfRelativeDimension.smooth 1 _
  have := Smooth.of_comp_of_etale f g
  obtain ⟨n, hn⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace f
  have : SmoothOfRelativeDimension (n + 0) (f ≫ g) := smoothOfRelativeDimension_comp n 0 f g
  have e := SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension (n := n + 0) (m := 1)
    (f ≫ g) (Classical.arbitrary X)
  exact e ▸ hn

/-- Restrict the original smooth variety to an affine open, without
extending its field of constants or taking a cover of the variety. -/
theorem exists_geometric_curve_chart [IsIntegral X] (p : X ⟶ Spec (.of k))
    (n : ℕ) [SmoothOfRelativeDimension (n + 1) p] :
    ∃ (U S : Scheme.{u}) (j : U ⟶ X) (m : U ⟶ S) (q : S ⟶ Spec (.of k)),
      IsAffine U ∧ IsIntegral U ∧ IsAffine S ∧ IsIntegral S ∧ IsOpenImmersion j ∧
      SmoothOfRelativeDimension 1 m ∧ SmoothOfRelativeDimension n q ∧
      GeometricallyIntegral m ∧ m ≫ q = j ≫ p := by
  obtain ⟨Y, W, j, r, t, _, _, _, _, _, _, _, hj, _⟩ :=
    exists_smooth_curve_chart p n (Classical.arbitrary X)
  have : Smooth t := SmoothOfRelativeDimension.smooth n _
  have : Smooth r := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨A, hA, ha, B, b, _, _, _, _, C, i, _, _, _, hgi, _⟩ :=
    exists_finiteEtale_geometricallyIntegral_component t r
  let d := i ≫ Limits.pullback.snd r (b ≫ A.ι)
  have : GeometricallyIntegral d := hgi
  have : Nonempty A.toScheme := hA.to_subtype
  have : IsAffine A.toScheme := ha
  have : IsIntegral A.toScheme := isIntegral_of_isOpenImmersion A.ι
  have hlift := exists_finiteEtale_map_of_clopen_pullback (C := C) r (𝟙 Y) A b
  rw [Category.id_comp] at hlift
  obtain ⟨c, _, _, hc, _⟩ := hlift i
  have : Nonempty (r ⁻¹ᵁ A).toScheme := ⟨c (Classical.arbitrary C)⟩
  have : IsIntegral (r ⁻¹ᵁ A).toScheme := isIntegral_of_isOpenImmersion (r ⁻¹ᵁ A).ι
  have : IsAffine (r ⁻¹ᵁ A).toScheme := ha.preimage r
  obtain ⟨P, hP, m, hm, hgm⟩ := exists_geometric_factor_of_square c d (r ∣_ A) b
    ((Category.assoc _ _ _).trans hc.symm)
  have : IsFiniteEtale P.hom := P.prop
  have : IsAffine P.left := isAffine_of_isAffineHom (Y := A.toScheme) P.hom
  have : IsNormalIntegral A.toScheme := Smooth.isNormalIntegral_of_isIntegral (A.ι ≫ t)
  have := isConnected_of_connectedSpace_left P
  have : IsIntegral P.left := isIntegral_left_of_isConnected_finiteEtale P
  have hr : SmoothOfRelativeDimension 1 (r ∣_ A) :=
    MorphismProperty.of_isPullback
      (P := fun {D F : Scheme.{u}} (f : D ⟶ F) ↦ SmoothOfRelativeDimension 1 f)
      (isPullback_morphismRestrict r A).flip inferInstance
  have : SmoothOfRelativeDimension 1 (m ≫ P.hom) := hm.symm ▸ hr
  have : SmoothOfRelativeDimension n (A.ι ≫ t) :=
    by simpa only [zero_add] using smoothOfRelativeDimension_comp 0 n A.ι t
  refine ⟨_, _, (r ⁻¹ᵁ A).ι ≫ j, m, P.hom ≫ A.ι ≫ t, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, dimension_one_over_etale m P.hom, ?_, hgm, ?_⟩
  · simpa only [zero_add] using smoothOfRelativeDimension_comp 0 n P.hom (A.ι ≫ t)
  · rw [← Category.assoc, hm, ← Category.assoc, morphismRestrict_ι, Category.assoc, hj,
      Category.assoc]

end AlgebraicGeometry.FiniteEtale
