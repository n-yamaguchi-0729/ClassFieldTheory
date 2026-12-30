/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.TameAt
import Nyll.ValuedFieldTheory.Ramification.LocalField.PositiveUpper

/-! # Tameness at a number field place away from the exponent -/

public section

noncomputable section

universe u

open scoped NumberField ValuativeRel
open IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity GlobalClassFieldTheory.GlobalClassFields
open AlgebraicNumberTheory.Valuations LocalFieldTheory LocalClassFieldTheory
open RamificationTheory.LocalField

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))

private theorem unit_completion {n : ℕ} (hn : (n : 𝓞 K) ∉ v.asIdeal) :
    let C := (NumberField.HeightOneSpectrum.adicAbv K v).Completion
    let : ValuativeRel C := finitePlaceLocalArtinCompletionValuativeRel v
    let : IsNonarchimedeanLocalField C :=
      finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
    IsUnit (n : (localCompleteDVF C).valuationSubring) := by
  intro C _ _
  have hv := (NumberField.FinitePlace.norm_eq_one_iff_notMem K v n).mpr hn
  rw [map_natCast, map_natCast] at hv
  have hc : ‖(n : C)‖ = 1 := by
    rw [← finitePlaceCompletionRingEquiv_norm v, map_natCast, hv]
  let r := (localCompleteDVF C).valuation
  apply (Valuation.valuationSubring.integers r).isUnit_iff_valuation_eq_one.mpr
  rw [map_natCast]
  apply le_antisymm
  · simpa only [map_natCast] using (Valuation.valuationSubring.integers r).map_le_one n
  · change 1 ≤ ValuativeRel.valuation C n
    rw [← map_one (ValuativeRel.valuation C), ← Valuation.Compatible.vle_iff_le]
    change ‖(1 : C)‖ ≤ ‖(n : C)‖
    rw [norm_one, hc]

local notation "Ω" => SeparableClosure K

/-- The finite upper groups vanish at every positive depth if the
finite level has exponent invertible at the given place. -/
theorem upperImage_eq_bot_of_exponent (E : IntermediateField K Ω)
    [FiniteDimensional K E] [IsGalois K E] {n : ℕ} (hn : (n : 𝓞 K) ∉ v.asIdeal)
    (he : ∀ σ : Gal(E/K), σ ^ n = 1) (t : ℝ) (ht : 0 < t) :
    upperImage K v E t = ⊥ := by
  let := NumberField.of_module_finite K E
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := E) v
  let U := LocalizedCompletion vK w
  let : Algebra vK.Completion U := finitePlaceLocalArtinLocalizedAlgebra v w
  let : FiniteDimensional vK.Completion U := finitePlaceLocalArtinFiniteDimensional v w
  let : IsGalois vK.Completion U := HilbertRamification.algebraicLocalization_isGalois vK w
  let : ValuativeRel vK.Completion := finitePlaceLocalArtinCompletionValuativeRel v
  let : IsNonarchimedeanLocalField vK.Completion :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  let f : Gal(U/vK.Completion) →* Gal(E/K) := finitePlaceLocalToGlobalMonoidHom v w
  have hi : Function.Injective f := by
    let e := HilbertRamification.decompositionGroupEquivAlgebraicLocalizationAut vK
      (RayClass.adicAbv_isNontrivial v) w
    exact Subtype.val_injective.comp e.symm.injective
  exact positive_upper_map_eq_bot vK.Completion U f hi (unit_completion K v hn) he t ht

/-- No commutativity hypothesis on the finite quotient. -/
theorem tameAt_of_exponent (H : Subgroup Gal(Ω/K)) [H.Normal] (ho : IsOpen (H : Set Gal(Ω/K)))
    {n : ℕ} (hn : (n : 𝓞 K) ∉ v.asIdeal) (he : ∀ σ : Gal(Ω/K), σ ^ n ∈ H) :
    TameAt K v H := by
  let F := IntermediateField.fixedField H
  have hf : F.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩
  have : FiniteDimensional K F := (InfiniteGalois.isOpen_iff_finite F).mp (hf.symm ▸ ho)
  have : IsGalois K F := (InfiniteGalois.normal_iff_isGalois F).mp (by rw [hf]; infer_instance)
  have hp (σ : Gal(F/K)) : σ ^ n = 1 := by
    obtain ⟨γ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := F) Ω σ
    rw [← map_pow]
    exact MonoidHom.mem_ker.mp (by rw [F.restrictNormalHom_ker, hf]; exact he γ)
  refine ⟨F, inferInstance, inferInstance, hf.le, fun t ht _ => ?_⟩
  rw [upperImage_eq_bot_of_exponent K v F hn hp t ht]
  exact bot_le

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
