/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.EtaleTrivialization
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # Descent from an étale neighborhood of the generic point -/

public section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] {X Y : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsSeparated p] [QuasiCompact p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (φ : Classes p →+ T) (hφ : Continuous φ)

include ht hφ in
/-- Extension across reciprocity is equivalent to triviality on the
points of a single étale neighborhood. -/
theorem interpolates_iff_etaleTrivial : Interpolates p φ (𝟙 X) ↔ EtaleTrivial p φ :=
  ⟨fun h => Interpolates.etaleTrivial p h, interpolates_of_etaleTrivial p ht φ hφ⟩

variable [IsIntegral Y] (i : Y ⟶ X) [Etale i]

include ht hφ in
/-- It is enough to interpolate the character after any étale base change
with nonempty integral source. No bound on the image is needed in advance. -/
theorem interpolates_of_etale (h : Interpolates p φ i) : Interpolates p φ (𝟙 X) := by
  obtain ⟨W, hW, he⟩ := h.exists_cover
  have := connectedSpace_left_of_isConnected W
  let b : W.left ⟶ Y := W.hom
  have : IsFiniteEtale b := W.prop
  apply interpolates_of_etaleTrivial p ht φ hφ
  refine ⟨W.left, b ≫ i, isIntegral_of_smooth_of_preconnectedSpace (b ≫ i ≫ p),
    inferInstance, ?_⟩
  intro F _ _ a
  rw [← Category.assoc]
  exact (he (a ≫ b)).mpr ⟨a, rfl⟩

/-- The open subgroup assertion descends through an étale neighborhood.
The morphism may have nonconstant degree and need not be surjective. -/
theorem openCorrespondence_of_etale [QuasiCompact i] [IsSeparated (i ≫ p)]
    (y : Spec (.of L) ⟶ Y) (z : Spec (.of Ω) ⟶ X) (h : OpenCorrespondence (i ≫ p) y) :
    OpenCorrespondence p z := by
  apply openCorrespondence_of_interpolation p z
  intro T _ _ _ ht φ hc
  let f := mapClasses (i ≫ p) p i rfl
  have hf : Continuous f := continuous_mapClasses _ _ _ _
  apply interpolates_of_etale p ht φ hc i
  intro M _ _ w
  obtain ⟨ψ, hψ, he⟩ := h.interpolates ht (φ.comp f) (hc.comp hf) M w
  refine ⟨ψ, hψ, ?_⟩
  intro F _ _ a
  rw [he, Category.comp_id, AddMonoidHom.comp_apply]
  exact congrArg φ (mapClasses_fieldClass (i ≫ p) p i rfl a)

end HigherDimensionalClassFieldTheory.Wiesend
