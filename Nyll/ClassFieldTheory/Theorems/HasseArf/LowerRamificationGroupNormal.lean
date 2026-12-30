module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.Definitions.HasseArf.LowerRamificationGroup

/-!
# Normality of lower ramification groups

Every level of the lower ramification filtration is normal in the
decomposition group: conjugation preserves the maximal-ideal powers that
define the filtration.
-/

public section

namespace ClassFieldTheory

universe u v

/-- Each lower ramification group is normal in the decomposition group. -/
theorem lowerRamificationGroup_normal
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) (n : ℕ) :
    (lowerRamificationGroup K A n).Normal where
  conj_mem := by
    intro σ hσ γ
    change ∀ x : A,
      (γ * σ * γ⁻¹) • x - x ∈ (IsLocalRing.maximalIdeal A) ^ (n + 1)
    intro x
    have stable {y : A} (hy : y ∈ IsLocalRing.maximalIdeal A ^ (n + 1)) :
        γ • y ∈ IsLocalRing.maximalIdeal A ^ (n + 1) := by
      let e := MulSemiringAction.toRingAut (A.decompositionSubgroup K) A γ
      have h := Ideal.mem_map_of_mem (I := IsLocalRing.maximalIdeal A ^ (n + 1))
        (x := y) (e : A →+* A) hy
      rwa [Ideal.map_pow, IsLocalRing.map_ringEquiv_maximalIdeal] at h
    simpa only [smul_sub, mul_smul, smul_inv_smul] using stable (hσ (γ⁻¹ • x))

end ClassFieldTheory
