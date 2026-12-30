/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Normalized orders at primes of a Dedekind domain -/

public section

open IsDedekindDomain WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (v : HeightOneSpectrum R)
    (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra R A] [IsLocalization.AtPrime A v.asIdeal]

/-- Localization preserves the normalization of the discrete valuation,
since the contracted powers of the maximal ideal are the original powers. -/
theorem intValuation_atPrime (x : R) :
    (IsDiscreteValuationRing.maximalIdeal A).intValuation (algebraMap R A x) =
      v.intValuation x := by
  let w := IsDiscreteValuationRing.maximalIdeal A
  have he (n : ℕ) : w.intValuation (algebraMap R A x) ≤ exp (-(n : ℤ)) ↔
      v.intValuation x ≤ exp (-(n : ℤ)) := by
    rw [intValuation_le_pow_iff_mem, intValuation_le_pow_iff_mem,
      ← IsLocalization.AtPrime.under_maximalIdeal_pow v.asIdeal A n]
    rfl
  by_cases hx : x = 0
  · simp only [hx, map_zero]
  have hx' : algebraMap R A x ≠ 0 := (map_ne_zero_iff _
    (IsLocalization.injective A v.asIdeal.primeCompl_le_nonZeroDivisors)).mpr hx
  apply le_antisymm
  · rw [v.intValuation_if_neg hx]
    exact (he _).mpr (v.intValuation_if_neg hx).le
  · rw [w.intValuation_if_neg hx']
    exact (he _).mp (w.intValuation_if_neg hx').le

/-- Stalk orders and normalized prime valuations have opposite
multiplicative signs. The field identification is explicit. -/
theorem ordFrac_atPrime {K L : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra A L] [IsFractionRing A L] (e : K →+* L)
    (he : ∀ x : R, e (algebraMap R K x) = algebraMap A L (algebraMap R A x)) (f : K) :
    Ring.ordFrac A (e f) = (v.valuation K f)⁻¹ := by
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := R) f
  rw [map_div₀, he, he, map_div₀, Ring.ordFrac_eq_intValuation,
    Ring.ordFrac_eq_intValuation, v.intValuation_atPrime A, v.intValuation_atPrime A,
    map_div₀, valuation_of_algebraMap, valuation_of_algebraMap, inv_div]
  exact (inv_div_inv _ _).trans rfl

end IsDedekindDomain.HeightOneSpectrum
