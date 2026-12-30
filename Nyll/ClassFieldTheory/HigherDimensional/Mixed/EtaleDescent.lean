/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.EtaleTrivialization
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.OpenImage
import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplittingDensity
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal

/-! # Arithmetic reciprocity descends along an étale neighbourhood -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    {X Y : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p]
    [IsSeparated p] [IsDominant p] (hX : IsRegular X)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (φ : Classes p →+ T) (hφ : Continuous φ)

include hX hφ in
theorem interpolates_iff_etaleTrivial : Interpolates p φ (𝟙 X) ↔ EtaleTrivial p φ :=
  have := isNormal_of_isRegular X hX
  ⟨fun h ↦ Interpolates.etaleTrivial p h, interpolates_of_etaleTrivial p hX φ hφ⟩

variable [IsIntegral Y] (i : Y ⟶ X) [Etale i]

include hX hφ in
/-- One can interpolate after passing to any integral étale neighbourhood
of the generic point, even one which omits some vertical fibres. -/
theorem interpolates_of_etale (h : Interpolates p φ i) : Interpolates p φ (𝟙 X) := by
  have := isNormal_of_isRegular X hX
  have := isNormal_of_etale i
  obtain ⟨W, hW, he⟩ := h.exists_cover
  have := connectedSpace_left_of_isConnected W
  let b : W.left ⟶ Y := W.hom
  have : IsFiniteEtale b := W.prop
  apply interpolates_of_etaleTrivial p hX φ hφ
  refine ⟨W.left, b ≫ i, (normal_cover W).1, inferInstance, ?_⟩
  intro F _ _ a
  rw [← Category.assoc]
  exact (he (a ≫ b)).mpr ⟨a, rfl⟩

include hX in
/-- Descent includes surjectivity, the full kernel, and the quotient topology. -/
theorem arithmeticSequence_of_etale [QuasiCompact i] [IsSeparated (i ≫ p)]
    (y : Spec (.of L) ⟶ Y) (z : Spec (.of Ω) ⟶ X)
    (h : ArithmeticSequence (i ≫ p) y) : ArithmeticSequence p z := by
  have := isNormal_of_isRegular X hX
  apply arithmeticSequence_of_primary p z (OpenImage.of_etale p z y i (h.openImage _ _))
  intro ℓ _ χ _ hc
  let : TopologicalSpace (AddCircle (1 : ℚ)) := ⊥
  have : DiscreteTopology (AddCircle (1 : ℚ)) := ⟨rfl⟩
  let f := mapClasses (i ≫ p) p i
  have hf : Continuous f := continuous_mapClasses _ _ _
  apply interpolates_of_etale p hX χ hc i
  intro M _ _ w
  obtain ⟨ψ, hψ, he⟩ := h.interpolates (χ.comp f) (hc.comp hf) M w
  refine ⟨ψ, hψ, ?_⟩
  intro F _ _ a
  rw [he, Category.comp_id, AddMonoidHom.comp_apply]
  exact congrArg χ (mapClasses_fieldClass (i ≫ p) p i a)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
