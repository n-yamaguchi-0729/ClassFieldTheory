/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.Domination
public import Nyll.EtaleFundamentalGroups.Frobenius.OpenCurve
public import Nyll.SchemeTheory.Morphisms.FiniteEtaleCurveComponent
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Frobenius density in a smooth family of curves over a curve -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {W Y : Scheme.{u}} [IsIntegral W] [IsIntegral Y]
    (p : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 p]
    (r : Y ⟶ W) [SmoothOfRelativeDimension 1 r] [IsSeparated r] [QuasiCompact r]
    [GeometricallyIntegral r] (z : Spec (.of Ω) ⟶ Y)

include p r

/-- Density for a smooth family of geometrically integral curves over a smooth
curve. The family and its base are allowed to be nonproper. -/
theorem dense_fieldFrobeniusElements_curve_family : Dense (fieldFrobeniusElements z) := by
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have : Smooth r := SmoothOfRelativeDimension.smooth 1 r
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (r ≫ p)
  have : IsNormalIntegral Y := Smooth.isNormalIntegral_of_isIntegral (r ≫ p)
  apply dense_fieldFrobeniusElements_of_smul
  intro V _ w g
  have : ConnectedSpace V.left := connectedSpace_left_of_isConnected V
  have : IsFiniteEtale V.hom := V.prop
  obtain ⟨A, hA, ha, B, b, C, c, d, l, _, _, _, _, _, _, _, _, hd, hc, hl⟩ :=
    exists_finiteEtale_curve_component (V := V.left) p r V.hom
  have : Nonempty A.toScheme := hA.to_subtype
  have : IsAffine A.toScheme := ha
  have : IsIntegral A.toScheme := isIntegral_of_isOpenImmersion A.ι
  have : Nonempty (r ⁻¹ᵁ A).toScheme := ⟨c (Classical.arbitrary C)⟩
  have : IsIntegral (r ⁻¹ᵁ A).toScheme := isIntegral_of_isOpenImmersion (r ⁻¹ᵁ A).ι
  have : IsFiniteEtale b := ⟨⟩
  have : IsFiniteEtale c := ⟨⟩
  have : ConnectedSpace (FiniteEtale.mk c).left := inferInstanceAs (ConnectedSpace C)
  have : @GeometricallyIntegral (FiniteEtale.mk c).left (FiniteEtale.mk b).left d := hd
  let y := (r ⁻¹ᵁ A).toScheme.algClosedPointHom (Classical.arbitrary _)
  have : SmoothOfRelativeDimension 1 (A.ι ≫ p) := smoothOfRelativeDimension_comp 0 1 A.ι p
  have : SmoothOfRelativeDimension 1 (r ∣_ A) :=
    MorphismProperty.of_isPullback
      (P := fun {D F : Scheme.{u}} (f : D ⟶ F) ↦ SmoothOfRelativeDimension 1 f)
      (isPullback_morphismRestrict r A).flip inferInstance
  refine exists_fieldFrobenius_smul_of_dominating_cover z (r ⁻¹ᵁ A).ι y V
    (FiniteEtale.mk c) l hl ?_ w g
  intro g'
  refine exists_fieldFrobenius_action_of_fibres (r ∣_ A) y
    (dense_fieldFrobeniusElements_curve (A.ι ≫ p) _) ?_
    (FiniteEtale.mk c) (FiniteEtale.mk b) d hc g'
  intro E _ _ x _ L _ _ t
  exact dense_fieldFrobeniusElements_curve (Limits.pullback.snd (r ∣_ A) x) t

end AlgebraicGeometry.FiniteEtale
