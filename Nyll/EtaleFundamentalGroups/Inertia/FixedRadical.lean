/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.FiniteIdealTameExactness
public import Nyll.EtaleFundamentalGroups.Inertia.FiniteIdealTameRamification

/-! # The tame character at an inertia element fixing a radical -/

public section

open RamificationTheory.HilbertRamification.DiscreteValuationRing
open scoped Pointwise

namespace EtaleFundamentalGroups.Inertia

universe u

variable {A B G : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] [FaithfulSMul A B]
    [Group G] [Finite G] [MulSemiringAction G B]
    (Q : Ideal B) [Q.IsPrime] [Q.LiesOver (IsLocalRing.maximalIdeal A)] (hQ : Q ≠ ⊥)
    {π : A} (hπ : Irreducible π) {n : ℕ} {γ : B} (hγ : γ ^ n = algebraMap A B π)

include hπ hγ in
/-- An actual root of a uniformizer gives the complementary divisor
of the ramification index annihilating the tame character. -/
theorem exists_tame_power_of_fixed_radical (σ : Q.inertia G) (hσ : σ.val • γ = γ) :
    ∃ m : ℕ, Q.ramificationIdx A = n * m ∧
      finiteIdealTameCharacterGroupMap B G Q hQ σ ^ m = 1 := by
  let R := Localization.AtPrime Q
  let : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hQ R
  let t := algebraMap B R γ
  have he : t ^ n = algebraMap B R (algebraMap A B π) := by
    rw [← hγ, map_pow]
  have hne : γ ≠ 0 := by
    intro h
    by_cases hn : n = 0
    · rw [hn, pow_zero] at hγ
      exact hπ.not_isUnit ((FaithfulSMul.algebraMap_injective A B)
        ((map_one _).trans hγ) ▸ isUnit_one)
    rw [h, zero_pow hn] at hγ
    exact hπ.ne_zero ((FaithfulSMul.algebraMap_injective A B)
      (hγ.symm.trans (map_zero _).symm))
  have ht : t ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp
    (IsLocalization.nonZeroDivisors_le_comap Q.primeCompl R
      (mem_nonZeroDivisors_iff_ne_zero.mpr hne))
  refine ⟨(IsDiscreteValuationRing.addVal R t).toNat, ?_, ?_⟩
  · rw [ramificationIdx_eq_ord_localized_uniformizer Q π hπ, ← he, Ring.ord_eq_addVal,
      IsDiscreteValuationRing.addVal_pow, nsmul_eq_mul, ENat.toNat_mul, ENat.toNat_natCast]
  · let τ := idealLocalizationInertiaGroupMap B G Q σ
    have hf : τ.val • t = t := by
      unfold t
      rw [SchemeTheory.stabilizerLocalization_smul_algebraMap, show τ.val.val • γ = γ from hσ]
    exact Subtype.ext (inertiaResidueCharacter_pow_addVal_eq_one_of_fixed R
      (MulAction.stabilizer G Q) τ t ht hf)

end EtaleFundamentalGroups.Inertia
