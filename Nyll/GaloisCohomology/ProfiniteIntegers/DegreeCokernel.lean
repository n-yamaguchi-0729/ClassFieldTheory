/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteInteger
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The degree quotient by ordinary integers -/

@[expose] public section

noncomputable section

namespace ClassFormation

/-- The quotient map to the abstract group ℤ̂/ℤ. -/
def degreeModInt : ZHat →+ ZHat ⧸ (Int.castRingHom ZHat).toAddMonoidHom.range :=
  QuotientAddGroup.mk' _

/-- The zero class consists of all signed integer degrees. -/
theorem degreeModInt_eq_zero_iff (x : ZHat) :
    degreeModInt x = 0 ↔ ∃ n : ℤ, (n : ZHat) = x :=
  QuotientAddGroup.eq_zero_iff x

/-- A closed subgroup containing a positive integer maps onto ℤ̂/ℤ.
Subtract an integer representative modulo that positive integer before
lifting. In particular no degree-one hypothesis is needed. -/
theorem surjective_degreeModInt_comp {B : Type*} [AddGroup B] (δ : B →+ ZHat)
    (hc : IsClosed (Set.range δ)) {b : B} {n : ℕ} (hn : 0 < n) (he : δ b = n) :
    Function.Surjective (degreeModInt.comp δ) := by
  have hmul : ∀ x : ZHat, zHatMulNat n x ∈ Set.range δ := by
    intro x
    refine closure_minimal (s := Set.range (Int.castRingHom ZHat))
      (t := zHatMulNat n ⁻¹' Set.range δ) ?_
      (hc.preimage (map_continuous _)) (denseRange_intCast_zHat x)
    rintro _ ⟨a, rfl⟩
    refine ⟨a • b, ?_⟩
    rw [map_zsmul, he, zsmul_eq_mul, zHatMulNat_int]
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, mul_comm]
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  obtain ⟨r, hr⟩ := ZMod.intCast_surjective (zHatReduction n hn x)
  have h : x - (r : ZHat) ∈ (zHatMulNat n).toAddMonoidHom.range := by
    rw [zHatMulNat_range_eq_ker_reduction n hn]
    change zHatReduction n hn (x - (r : ZHat)) = 0
    rw [map_sub, zHatReduction_intCast, hr, sub_self]
  obtain ⟨t, ht⟩ := h
  obtain ⟨a, ha⟩ := hmul t
  refine ⟨a, ?_⟩
  change degreeModInt (δ a) = degreeModInt x
  rw [ha.trans ht, map_sub, (degreeModInt_eq_zero_iff _).mpr ⟨r, rfl⟩, sub_zero]

end ClassFormation
