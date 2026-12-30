module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.Definitions.HasseArf.RealLowerRamificationGroup

/-!
# Normality of real lower ramification groups

Conjugation preserves powers of the maximal ideal, so the real lower groups
are normal in the decomposition group.
-/

public section

namespace ClassFieldTheory

universe u v

/-- Each real lower ramification group is normal in its decomposition group. -/
theorem realLowerRamificationGroup_normal
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) (s : ℝ) :
    (realLowerRamificationGroup K A s).Normal where
  conj_mem := by
    intro σ hσ γ
    change ∀ x : A,
      (γ * σ * γ⁻¹) • x - x ∈
        (IsLocalRing.maximalIdeal A) ^ (Int.ceil (s + 1)).toNat
    intro x
    have stable {y : A} (hy : y ∈ IsLocalRing.maximalIdeal A ^ (Int.ceil (s + 1)).toNat) :
        γ • y ∈ IsLocalRing.maximalIdeal A ^ (Int.ceil (s + 1)).toNat := by
      let e := MulSemiringAction.toRingAut (A.decompositionSubgroup K) A γ
      have h := Ideal.mem_map_of_mem (I := IsLocalRing.maximalIdeal A ^ (Int.ceil (s + 1)).toNat)
        (x := y) (e : A →+* A) hy
      rwa [Ideal.map_pow, IsLocalRing.map_ringEquiv_maximalIdeal] at h
    simpa only [smul_sub, mul_smul, smul_inv_smul] using stable (hσ (γ⁻¹ • x))

end ClassFieldTheory
