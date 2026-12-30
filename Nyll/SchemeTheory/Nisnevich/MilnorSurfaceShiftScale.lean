/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceShiftUnits

/-! # Unit rescaling of shifts and cancellation of common divisors -/

@[expose] public section

noncomputable section

universe u v

open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R] [IsNoetherianRing R]
    (J : Ideal R) (hdim : ringKrullDim R = 2) {a b n : R}

omit [IsLocalRing R] [IsDomain R] [IsNoetherianRing R] in
private theorem shift_nonzero {t d : R} (ht : ¬ b ∣ t) (r : Rˣ) (h : t + b * r = d) :
    d ≠ 0 := by
  intro hd
  rw [hd, add_eq_zero_iff_eq_neg] at h
  exact ht ⟨-r, by rw [h, mul_neg]⟩

include hdim in
theorem exists_scaled_shift_precision (hn : n ∈ J) (hb : Prime b)
    (ha : ¬ b ∣ a * (a + n)) (s : Rˣ) :
    ∃ m : ℕ, ∀ d : R, d - (a * s + b) ∈ maximalIdeal R ^ m →
      d ≠ 0 ∧ d + n * s ≠ 0 ∧
      ∃ r c l : Rˣ, (l : R) - 1 ∈ J ∧
        a * s + b * r = d * c ∧
        a * s + n * s + b * r = (d + n * s) * c * l := by
  have hh : ¬ b ∣ a * s * (a * s + n * s) := by
    intro h
    apply ha
    rw [← add_mul, mul_mul_mul_comm] at h
    have h' := dvd_mul_of_dvd_left h (↑(s * s)⁻¹ : R)
    rw [mul_assoc, ← Units.val_mul, Units.mul_inv, mul_one] at h'
    exact h'
  obtain ⟨m, hm⟩ := exists_shift_precision J hdim (J.mul_mem_right (s : R) hn) hb hh
  refine ⟨m, fun d hd => ?_⟩
  obtain ⟨r, c, l, hl, h, h'⟩ := hm d hd
  refine ⟨?_, ?_, r, c, l, hl, h, h'⟩
  · have hne := shift_nonzero (fun h => hh (dvd_mul_of_dvd_left h _)) r h
    exact left_ne_zero_of_mul hne
  · have hne := shift_nonzero (fun h => hh (dvd_mul_of_dvd_right h _)) r h'
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hne)

variable {F : Type u} [Field F] {A : Type v} [AddCommGroup A] (φ : K F 2 →+ A)

/-- A correction of order one at the prime of `b` gives no contribution to
the pairing with `b` when the auxiliary power kills the target. -/
theorem fieldPair_correction {t b g : Fˣ} {m : ℕ} (hm : ∀ z : A, m • z = 0)
    (ht : (t : F) * ((b : F) + (g : F) ^ m) = b)
    (hneg : φ (fieldPair t (-1)) = 0) : φ (fieldPair t b) = 0 := by
  have h : (t : F) + ↑(t * g ^ m / b) = 1 := by
    rw [Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val,
      add_div' _ _ _ b.ne_zero, ← mul_add, ht, div_self b.ne_zero]
  have e := congrArg φ (fieldPair_steinberg _ _ h)
  rw [fieldPair_div_right, fieldPair_mul_right, fieldPair_self, ← zpow_natCast,
    fieldPair_zpow_right, natCast_zsmul, map_sub, map_add, map_neg, hneg, neg_zero,
    map_nsmul, hm, zero_add, map_zero, zero_sub, neg_eq_zero] at e
  exact e

end AlgebraicGeometry.RingMilnor.Surface
