/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceGermPrecision

/-! # Choosing a shifted denominator to finite precision

Write `a` and `a+n` for a denominator and numerator with `n` in the
modulus. For a prime element `b` not dividing either, any sufficiently
close approximation to `a+b` works as a shifted denominator up to units.
The two unit factors differ by a principal unit for the original modulus.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] [IsLocalRing R]

private theorem unit_add_small (x : R) (hx : x ∈ maximalIdeal R) : IsUnit (1 + x) := by
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [map_add, map_one, (residue_eq_zero_iff _).mpr hx, add_zero]
  exact one_ne_zero

variable (J : Ideal R) {a b n d : R}

theorem exists_shift_factors (hn : n ∈ J) {t e : R}
    (ht : t ∈ maximalIdeal R) (he : e ∈ maximalIdeal R)
    (h : b * t + a * (a + n) * e = d - (a + b)) :
    ∃ r c l : Rˣ, (l : R) - 1 ∈ J ∧
      a + b * r = d * c ∧ (a + n) + b * r = (d + n) * c * l := by
  let u := (unit_add_small _ ((maximalIdeal R).mul_mem_left a he)).unit
  let v := (unit_add_small _ ((maximalIdeal R).mul_mem_left (a + d + n) he)).unit
  let w := (unit_add_small _ ((maximalIdeal R).mul_mem_left (a + n) he)).unit
  let r := (unit_add_small t ht).unit * v⁻¹
  let c := u * v⁻¹
  let l := w * u⁻¹
  have hu : (u : R) = 1 + a * e := rfl
  have hv : (v : R) = 1 + (a + d + n) * e := rfl
  have hw : (w : R) = 1 + (a + n) * e := rfl
  have hr : (r : R) * v = 1 + t := by
    change (1 + t) * (↑v⁻¹ : R) * v = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hc : (c : R) * v = u := by
    change (u : R) * ↑v⁻¹ * v = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hl : (u : R) * l = w := by
    change (u : R) * ((w : R) * ↑u⁻¹) = _
    rw [mul_left_comm, Units.mul_inv, mul_one]
  refine ⟨r, c, l, ?_, ?_, ?_⟩
  · have hm : (u : R) * ((l : R) - 1) = n * e := by
      rw [mul_sub, hl, mul_one, hu, hw]
      ring
    have h' := J.mul_mem_left (↑u⁻¹) (hm.symm ▸ J.mul_mem_right e hn)
    rwa [← mul_assoc, Units.inv_mul, one_mul] at h'
  · apply v.isUnit.mul_right_cancel
    rw [add_mul, mul_assoc b, hr, mul_assoc d, hc, hv, hu, sub_eq_iff_eq_add.mp h.symm]
    ring
  · apply v.isUnit.mul_right_cancel
    rw [add_mul, mul_assoc b, hr, mul_right_comm _ (l : R), mul_assoc (d + n), hc,
      mul_assoc, hl, hv, hw]
    rw [sub_eq_iff_eq_add.mp h.symm]
    ring

variable [IsDomain R] [IsNoetherianRing R] (hdim : ringKrullDim R = 2)

include hdim in
theorem exists_shift_precision (hn : n ∈ J) (hb : Prime b) (ha : ¬ b ∣ a * (a + n)) :
    ∃ m : ℕ, ∀ d : R, d - (a + b) ∈ maximalIdeal R ^ m →
      ∃ r c l : Rˣ, (l : R) - 1 ∈ J ∧
        a + b * r = d * c ∧ (a + n) + b * r = (d + n) * c * l := by
  have hp : ¬ Ideal.span {a * (a + n)} ≤ (primeDivisor hb).val.asIdeal := by
    rwa [primeDivisor_asIdeal, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨k, hk⟩ := exists_pow_le_branch_sup _ _ hdim hp
  refine ⟨k + 1, fun d hd => ?_⟩
  have h := (mul_le_mul_left hk (maximalIdeal R))
  rw [← pow_succ, primeDivisor_asIdeal, ← Ideal.add_eq_sup, add_mul, Ideal.add_eq_sup] at h
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (h hd)
  obtain ⟨t, ht, rfl⟩ := Ideal.mem_span_singleton_mul.mp hx
  obtain ⟨e, he, rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
  exact exists_shift_factors J hn ht he hxy

end AlgebraicGeometry.RingMilnor.Surface
