/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.CurveFamily
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.OpenCurveFamily

/-! # Frobenius density on the open sets of a pencil -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} {U : Scheme.{u}} [IsIntegral U]

/-- Every nonempty open of the total space of a pencil has dense Frobenius
classes. After shrinking the parameter curve, its fibres are still geometrically
integral and we can use density for the resulting family of open curves. -/
theorem dense_fieldFrobeniusElements_pencil (F : PointedCurveFibration p)
    (j : U ⟶ F.Y) [IsOpenImmersion j] (z : Spec (.of Ω) ⟶ U) :
    Dense (fieldFrobeniusElements z) := by
  have := F.integralBase
  have := F.smoothBase
  have : Smooth F.toBase := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨-, hr, hs, hq, -⟩ := F.open_family j
  let r := j ≫ F.π
  have : Smooth r := SmoothOfRelativeDimension.smooth 1 r
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (r ≫ F.toBase)
  have : IsNormalIntegral U := Smooth.isNormalIntegral_of_isIntegral (r ≫ F.toBase)
  obtain ⟨O, hO, -, ht, hg⟩ := F.exists_geometricallyIntegral_restrict j
  have : Nonempty O.toScheme := hO.to_subtype
  have : IsIntegral O.toScheme := isIntegral_of_isOpenImmersion O.ι
  obtain ⟨y₀, _⟩ := (r ∣_ O).surjective (Classical.arbitrary O.toScheme)
  have : Nonempty (r ⁻¹ᵁ O).toScheme := ⟨y₀⟩
  have : IsIntegral (r ⁻¹ᵁ O).toScheme := isIntegral_of_isOpenImmersion (r ⁻¹ᵁ O).ι
  have : SmoothOfRelativeDimension 1 (O.ι ≫ F.toBase) :=
    smoothOfRelativeDimension_comp 0 1 O.ι F.toBase
  have : SmoothOfRelativeDimension 1 (r ∣_ O) :=
    MorphismProperty.of_isPullback
      (P := fun {D B : Scheme.{u}} (f : D ⟶ B) ↦ SmoothOfRelativeDimension 1 f)
      (isPullback_morphismRestrict r O).flip inferInstance
  let y := (r ⁻¹ᵁ O).toScheme.algClosedPointHom (Classical.arbitrary _)
  exact dense_fieldFrobeniusElements_of_surjective (r ⁻¹ᵁ O).ι y
    (fundamentalGroupHom_surjective_of_isOpenImmersion _ _)
    (dense_fieldFrobeniusElements_curve_family (O.ι ≫ F.toBase) (r ∣_ O) y) z

end AlgebraicGeometry.FiniteEtale
