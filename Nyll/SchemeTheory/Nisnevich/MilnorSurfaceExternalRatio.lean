/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceCorrection

/-! # A fractional approximation fixing the given point

Write the rational function as `a / b`. Multiply by
`(h*b + k) / (h*a + k)`. At the chosen point, `h` lies in the
modulus and `k` is invertible. At each exterior prime we interchange
their roles, additionally requiring that `k` be divisible by `a*b`
times the modulus. Thus at the chosen point the multiplier is
principal, and at exterior primes the corrected function is principal.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.DVR

variable {R F : Type u} [CommRing R] [Field F] [Algebra R F] (J : Ideal R)

local notation "ι" => algebraMap R F

theorem principal_of_ratio {a b : R} (ha : IsUnit a) (hb : IsUnit b) (h : a - b ∈ J)
    {u : Fˣ} (e : (u : F) * ι b = ι a) : u ∈ principal F J := by
  refine (mem_principal _ _ _).mpr ⟨ha.unit * hb.unit⁻¹, ?_, ?_⟩
  · have he := J.mul_mem_right (↑hb.unit⁻¹ : R) h
    rw [sub_mul, show b * (↑hb.unit⁻¹ : R) = 1 from hb.unit.mul_inv] at he
    exact he
  · apply mul_right_cancel₀ (hb.map (ι)).ne_zero
    change ι _ * ι (hb.unit : R) = _
    rw [← map_mul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one, ha.unit_spec, e]

variable [IsLocalRing R] (hJ : J ≠ ⊤)

include hJ in
theorem exists_external_multiplier {h k : R} (hh : h ∈ J) (hk : IsUnit k) (a b : R) :
    ∃ l ∈ principal F J, (l : F) * ι (h * a + k) = ι (h * b + k) := by
  have hu (c : R) : IsUnit (h * c + k) := by
    rw [add_comm]
    exact unit_add_of_mem_maximal hk (le_maximalIdeal hJ (J.mul_mem_right c hh))
  let l := unitInField R F ((hu b).unit * (hu a).unit⁻¹)
  have e : (l : F) * ι (h * a + k) = ι (h * b + k) := by
    change ι (↑(hu b).unit * ↑(hu a).unit⁻¹) * ι (↑(hu a).unit) = _
    rw [← map_mul, mul_assoc, Units.inv_mul, mul_one, IsUnit.unit_spec]
  refine ⟨l, principal_of_ratio J (hu _) (hu _) ?_ e, e⟩
  rw [add_sub_add_right_eq_sub]
  exact J.sub_mem (J.mul_mem_right b hh) (J.mul_mem_right a hh)

include hJ in
theorem principal_of_external_multiplier [IsDomain R] [IsFractionRing R F]
    {a b h k : R} (ha : a ≠ 0) (hh : IsUnit h) (hk : k ∈ Ideal.span {a * b} * J)
    {u l : Fˣ} (e : (u : F) * ι b = ι a) (el : (l : F) * ι (h * a + k) = ι (h * b + k)) :
    u * l ∈ principal F J := by
  obtain ⟨c, hc, rfl⟩ := Ideal.mem_span_singleton_mul.mp hk
  have hu (t : R) : IsUnit (h + t * c) :=
    unit_add_of_mem_maximal hh (le_maximalIdeal hJ (J.mul_mem_left _ hc))
  refine principal_of_ratio J (hu a) (hu b) ?_ ?_
  · rw [add_sub_add_left_eq_sub]
    exact J.sub_mem (J.mul_mem_left _ hc) (J.mul_mem_left _ hc)
  · apply mul_right_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr ha)
    rw [Units.val_mul, mul_assoc, mul_assoc, ← map_mul,
      show (h + b * c) * a = h * a + a * b * c by ring, el,
      show h * b + a * b * c = b * (h + a * c) by ring, map_mul, ← mul_assoc, e, mul_comm]

end AlgebraicGeometry.RingMilnor.DVR
