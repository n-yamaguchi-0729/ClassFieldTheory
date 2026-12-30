/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! # Normality from the complement of a reduced principal divisor -/

public section

open Polynomial

variable {R : Type*} [CommRing R] {y : R}

/-- An integral fraction with radical denominator has no denominator.
Reducing its scaled monic equation modulo the denominator gives a pure power. -/
theorem IsRadical.dvd_of_integral_mul {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] (hy : IsRadical y) {a : R} {z : K} (hz : IsIntegral R z)
    (h : algebraMap R K y * z = algebraMap R K a) : y ∣ a := by
  by_cases hunit : IsUnit y
  · exact hunit.dvd
  let I := Ideal.span {y}
  have : Nontrivial (R ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (mt Ideal.span_singleton_eq_top.mp hunit)
  let u := Ideal.Quotient.mk I
  have hu : u y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by rfl))
  obtain ⟨p, hp, he⟩ := hz
  have h0 := scaleRoots_eval₂_eq_zero (algebraMap R K) (s := y) he
  rw [h, eval₂_at_apply, ← map_zero (algebraMap R K)] at h0
  have h1 := congrArg u (IsFractionRing.injective R K h0)
  rw [map_zero, ← eval₂_at_apply, ← eval_map, map_scaleRoots _ _ _
    (by rw [hp.leadingCoeff, map_one]; exact one_ne_zero), hu, scaleRoots_zero,
    (hp.map u).leadingCoeff, one_smul, eval_pow, eval_X, ← map_pow] at h1
  exact hy _ _ (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1))

/-- Normality extends across a reduced principal divisor. -/
theorem IsIntegrallyClosed.of_radical_away [IsDomain R] (hy : IsRadical y) (hy0 : y ≠ 0)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.Away y S]
    [IsIntegrallyClosed S] : IsIntegrallyClosed R := by
  let K := FractionRing R
  have hu : IsUnit (algebraMap R K y) :=
    isUnit_iff_ne_zero.mpr (fun h => hy0 (IsFractionRing.to_map_eq_zero_iff.mp h))
  let : Algebra S K := (IsLocalization.Away.lift (S := S) y hu).toAlgebra
  have : IsScalarTower R S K :=
    IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.Away.lift_eq y hu a).symm
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers y) S K
  apply (isIntegrallyClosed_iff K).mpr
  intro z hz
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hz.tower_top (A := S))
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj y s
  have he : algebraMap R K y ^ n * z = algebraMap R K a := by
    have he := congrArg (algebraMap S K) ha
    rw [map_mul, map_pow, hs, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, mul_comm] at he
    exact he
  clear ha
  induction n generalizing a with
  | zero =>
    rw [pow_zero, one_mul] at he
    exact ⟨a, he.symm⟩
  | succ n ih =>
    rw [pow_succ', mul_assoc] at he
    obtain ⟨b, rfl⟩ := hy.dvd_of_integral_mul
      (((isIntegral_algebraMap (x := y)).pow n).mul hz) he
    rw [map_mul] at he
    exact ih (a := b) (mul_left_cancel₀ hu.ne_zero he)
