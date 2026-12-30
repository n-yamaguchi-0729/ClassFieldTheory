/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PointedCurveFibration
import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality

/-! # Open families in a pointed curve fibration -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.PointedCurveFibration

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
    (F : PointedCurveFibration p) {U : Scheme.{u}} [Nonempty U] (j : U ⟶ F.Y)
    [IsOpenImmersion j]

/-- On every nonempty open of the total space the structural map is still
a smooth separated family of curves, and the total space remains
geometrically integral over the ground field. -/
theorem open_family :
    IsIntegral U ∧ SmoothOfRelativeDimension 1 (j ≫ F.π) ∧ IsSeparated (j ≫ F.π) ∧
      QuasiCompact (j ≫ F.π) ∧ GeometricallyIntegral (j ≫ F.π ≫ F.toBase) := by
  have := F.integral
  have := F.smooth
  have := F.smoothBase
  have := F.geometricallyIntegral
  have : Smooth F.π := SmoothOfRelativeDimension.smooth 1 F.π
  have : Smooth F.toBase := SmoothOfRelativeDimension.smooth 1 F.toBase
  have : IsProper F.π := isProper_of_isProjectiveMorphism F.π F.projective
  have : IsLocallyNoetherian F.Y := LocallyOfFiniteType.isLocallyNoetherian (F.π ≫ F.toBase)
  have : Surjective (j ≫ F.π ≫ F.toBase) :=
    ⟨fun _ ↦ ⟨Classical.arbitrary U, Subsingleton.elim _ _⟩⟩
  exact ⟨isIntegral_of_isOpenImmersion j,
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (j ≫ F.π)), inferInstance, inferInstance,
    GeometricallyIntegral.comp_of_isOpenImmersion j (F.π ≫ F.toBase)⟩

/-- Smoothness gives an open image on the base. After shrinking into this image,
all fibres of the open family are nonempty and geometrically integral. -/
theorem exists_geometricallyIntegral_restrict :
    ∃ O : F.W.Opens, (O : Set F.W).Nonempty ∧ IsAffineOpen O ∧
      Surjective ((j ≫ F.π) ∣_ O) ∧ GeometricallyIntegral ((j ≫ F.π) ∣_ O) := by
  have := F.fibres
  have := F.smooth
  have : Smooth F.π := SmoothOfRelativeDimension.smooth 1 F.π
  let s := j ≫ F.π
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  let T : F.W.Opens := ⟨Set.range s.base, s.isOpenMap.isOpen_range⟩
  obtain ⟨O, ha, hu, hO⟩ := exists_isAffineOpen_mem_and_subset (show s u ∈ T from ⟨u, rfl⟩)
  have hsur : Surjective ((j ≫ F.π) ∣_ O) := by
    constructor
    intro t
    obtain ⟨v, hv⟩ : O.ι t ∈ Set.range s.base := hO t.property
    have hvO : v ∈ s ⁻¹ᵁ O := by
      change s v ∈ O
      rw [hv]
      exact t.property
    refine ⟨⟨v, hvO⟩, O.ι.isOpenEmbedding.injective ?_⟩
    exact (morphismRestrict_base_coe s O ⟨v, hvO⟩).trans hv
  refine ⟨O, ⟨s u, hu⟩, ha, hsur, ?_⟩
  rw [morphismRestrict_comp] at hsur ⊢
  have : Surjective ((j ∣_ F.π ⁻¹ᵁ O) ≫ (F.π ∣_ O)) := hsur
  exact GeometricallyIntegral.comp_of_isOpenImmersion (j ∣_ F.π ⁻¹ᵁ O) (F.π ∣_ O)

end AlgebraicGeometry.PointedCurveFibration
