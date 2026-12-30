/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.FixedRadical
public import Nyll.EtaleFundamentalGroups.Inertia.CyclicInertiaPower
public import Nyll.EtaleFundamentalGroups.Inertia.FiniteIdealTameFactorization
public import Nyll.EtaleFundamentalGroups.Inertia.FiniteIdealWildPrimary
import Mathlib.Algebra.CharP.Invertible

/-! # Triviality of bounded inertia characters after extracting a root -/

public section

namespace EtaleFundamentalGroups.Inertia

universe u

variable {A B : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.Finite A B] [Module.IsTorsionFree A B]
    [IsGaloisGroup (B ≃ₐ[A] B) A B]
    (Q : Ideal B) [Q.IsMaximal] [Q.LiesOver (IsLocalRing.maximalIdeal A)] (hQ : Q ≠ ⊥)

include hQ in
/-- Over a DVR, an inertia element fixing an n-th root of a uniformizer
is killed by all inertia characters of exponent dividing n, for n a unit. -/
theorem finite_inertia_eq_one_of_fixed_radical {π : A} (hπ : Irreducible π)
    {n : ℕ} (hn : IsUnit (n : A)) {γ : B} (hγ : γ ^ n = algebraMap A B π)
    {D : Type*} [Group D] (χ : Q.inertia (B ≃ₐ[A] B) →* D)
    (hχ : ∀ g, χ g ^ n = 1)
    (σ : Q.inertia (B ≃ₐ[A] B)) (hσ : σ.val γ = γ) : χ σ = 1 := by
  let G := B ≃ₐ[A] B
  let t := finiteIdealTameOrder B G Q hQ
  have : NeZero t := ⟨(finiteIdealTameOrder_pos B G Q hQ).ne'⟩
  let f : Q.inertia G →* rootsOfUnity t Q.ResidueField := finiteIdealTameCharacterGroupMap B G Q hQ
  obtain ⟨m, hm, he⟩ := exists_tame_power_of_fixed_radical Q hQ hπ hγ σ hσ
  refine cyclic_quotient_character_eq_one f (finiteIdealTameCharacterGroupMap_surjective B G Q hQ)
    ?_ ?_ χ hχ σ (show f σ ^ m = 1 from he)
  · have hk : Nat.card f.ker = finiteIdealWildOrder B G Q hQ := by
      change Nat.card (finiteIdealTameCharacterGroupMap B G Q hQ).ker = _
      rw [finiteIdealTameCharacterGroupMap_ker, finiteIdealWildSubgroup_card]
    obtain ⟨r, hr⟩ := finiteIdealWildOrder_exists_expChar_pow A B Q hQ
    rw [hk, hr]
    have hu : IsUnit (n : Q.ResidueField) := by
      simpa only [map_natCast] using
        hn.map ((algebraMap B Q.ResidueField).comp (algebraMap A B))
    apply Nat.Coprime.pow_right
    rcases CharP.char_is_prime_or_zero Q.ResidueField (ringChar Q.ResidueField) with hp | hp
    · rw [ringExpChar, max_eq_left hp.one_le]
      exact (hp.coprime_iff_not_dvd.mpr ((CharP.isUnit_natCast_iff hp).mp hu)).symm
    · rw [ringExpChar, hp]
      exact Nat.coprime_one_right n
  · obtain ⟨d, hd⟩ := finiteIdealTameOrder_mul_wildOrder_eq_ramificationIdx_mul A B Q hQ G
    rw [finiteIdealInertia_card_eq_tame_mul_wild B G Q hQ, hd, hm]
    exact dvd_mul_right _ _

end EtaleFundamentalGroups.Inertia
