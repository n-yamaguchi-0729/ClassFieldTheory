/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Ramification.LocalField.FirstRamificationComparison
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.RamificationPrimeToResidueTorsion

/-! # Positive upper groups and exponents prime to the residue characteristic -/

public section

noncomputable section

open LocalFieldTheory RamificationTheory.HilbertRamification
open RamificationTheory.HilbertRamification.Higher

namespace RamificationTheory.LocalField

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- All positive upper groups lie in the first lower group, before
passing to any abelian quotient. -/
theorem localUpper_le_first_lower (t : ℝ) (ht : 0 < t) :
    localUpperRamificationGroup K L t ≤ localLowerRamificationGroup K L 1 := by
  let h : DiscreteValuationField.DVF.HasUniqueValuationExtension
      (localCompleteDVF K).toDVF (chosenLocalExtensionCompleteDVF K L).toDVF :=
    chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K L
  let s := inverseHerbrandFunctionOfUniqueExtension
    (base := (localCompleteDVF K).toDVF)
    (target := (chosenLocalExtensionCompleteDVF K L).toDVF) h t
  have hs : 0 < s := by
    by_contra! hle
    have he : t = s :=
      (herbrandFunctionOfUniqueExtension_psi
        (base := (localCompleteDVF K).toDVF)
        (target := (chosenLocalExtensionCompleteDVF K L).toDVF) h t).symm.trans
          (DiscreteValuationField.AntitoneNormalSubgroupFiltration.herbrandFunction_of_nonpos
            (lowerRamificationFiltrationOfUniqueExtension
              (base := (localCompleteDVF K).toDVF)
              (target := (chosenLocalExtensionCompleteDVF K L).toDVF) h) hle)
    exact ht.not_ge (he.le.trans hle)
  have he : realRamificationExponent 1 ≤ realRamificationExponent s := by
    have hc : (1 : ℤ) < ⌈s + 1⌉ := Int.lt_ceil.mpr (by simpa only [Int.cast_one,
      lt_add_iff_pos_left] using hs)
    rw [show realRamificationExponent 1 = 2 by norm_num [realRamificationExponent]]
    unfold realRamificationExponent
    omega
  change localLowerRamificationGroup K L s ≤ _
  intro σ hσ a
  exact Ideal.pow_le_pow_right he (hσ a)

/-- A positive upper ramification group contains no nonidentity
element killed by a unit of the ground valuation ring. -/
theorem eq_one_of_positive_upper_of_pow (t : ℝ) (ht : 0 < t)
    {σ : Gal(L/K)} (hσ : σ ∈ localUpperRamificationGroup K L t) {n : ℕ}
    (hu : IsUnit (n : (localCompleteDVF K).valuationSubring)) (hp : σ ^ n = 1) :
    σ = 1 := by
  let A := (chosenLocalExtensionCompleteDVF K L).valuation.valuationSubring
  let : (localCompleteDVF K).valuation.HasExtension
      (chosenLocalExtensionCompleteDVF K L).valuation :=
    chosenLocalExtensionCompleteDVF_hasExtension K L
  have hn : (n : IsLocalRing.ResidueField A) ≠ 0 := by
    let r := (IsLocalRing.residue A).comp
      (algebraMap (localCompleteDVF K).valuationSubring A)
    simpa only [map_natCast] using (hu.map r).ne_zero
  have hm := localUpper_le_first_lower K L t ht hσ
  rw [localLowerRamificationGroup_one_eq_hilbertRamificationGroup] at hm
  let e := CompleteDVF.galEquivDecompositionGroup
    (base := localCompleteDVF K) (target := chosenLocalExtensionCompleteDVF K L)
  let H := ValuationSubring.ramificationGroup K A
  let f := (ValuationSubring.inertiaGroup K A).subtype
  change e σ ∈ H.map f at hm
  obtain ⟨τ, hτ, he⟩ := hm
  have ha : (⟨τ, hτ⟩ : H) ^ n = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    change f (τ ^ n) = 1
    rw [map_pow, he, ← map_pow, hp, map_one]
  have hb := ValuationSubring.ramificationGroup_eq_one_of_pow_eq_one_of_residue_natCast_ne_zero
    K A ⟨τ, hτ⟩ n hn ha
  apply e.injective
  rw [← he, show τ = 1 from congrArg Subtype.val hb, map_one, map_one]

/-- The image of each positive upper group is trivial in a faithful
finite representation of exponent invertible in the ground ring. -/
theorem positive_upper_map_eq_bot {G : Type*} [Group G] (f : Gal(L/K) →* G)
    (hi : Function.Injective f) {n : ℕ}
    (hu : IsUnit (n : (localCompleteDVF K).valuationSubring))
    (he : ∀ σ : G, σ ^ n = 1) (t : ℝ) (ht : 0 < t) :
    (localUpperRamificationGroup K L t).map f = ⊥ := by
  apply bot_unique
  rintro _ ⟨σ, hσ, rfl⟩
  have hp : σ ^ n = 1 := hi (by rw [map_pow, he, map_one])
  change f σ = 1
  rw [eq_one_of_positive_upper_of_pow K L t ht hσ hu hp, map_one]

end RamificationTheory.LocalField
