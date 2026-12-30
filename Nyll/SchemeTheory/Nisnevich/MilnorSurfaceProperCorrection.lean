/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceCorrection
public import Nyll.SchemeTheory.Nisnevich.MilnorSemilocalSmall

/-! # Controlling the other components of a rational parameter

To modify a parameter b at a single component, take b/(b+gᵐ). At the
other components g can be made sufficiently small that the result is
a prescribed principal unit, even where b has a zero or a pole.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.DVR

variable (R F : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F]

local notation "U" => principal F (⊤ : Ideal R)

theorem exists_correction_precision (I : Ideal R) (hI : I ≠ ⊥) (b : Fˣ) :
    ∃ a : Fˣ, ∀ g : Fˣ, g / a ∈ U → ∀ m : ℕ, 0 < m →
      ∀ d : Fˣ, (d : F) = (b : F) + (g : F) ^ m → b / d ∈ principal F I := by
  let J := maximalIdeal R * I
  obtain ⟨a, ha⟩ := exists_small_multiple R F J (maximal_mul_ne_bot hI) (-b⁻¹)
  refine ⟨a, fun g hg m hm d hd => ?_⟩
  cases m with
  | zero => exact (lt_irrefl 0 hm).elim
  | succ k =>
    obtain ⟨⟨c, hc, hc'⟩, e, he, he'⟩ := ha g hg
    obtain ⟨u, _, eu⟩ := (mem_principal _ _ _).mp hc'
    obtain ⟨v, hv, ev⟩ := (mem_principal _ _ _).mp he'
    have hu : algebraMap R F (1 - (u : R)) = g := by
      rw [map_sub, map_one, eu, ← hc, add_sub_cancel_left]
    have hv' : algebraMap R F ((v : R) - 1) = (g : F) / (b : F) := by
      rw [Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val, neg_mul, ← div_eq_inv_mul,
        ← sub_eq_add_neg] at he
      rw [map_sub, map_one, ev, ← he, sub_sub_cancel]
    let t := ((v : R) - 1) * (1 - (u : R)) ^ k
    have ht : t ∈ J := J.mul_mem_right _ hv
    have et : (↑(d / b) : F) = ↑(1 : Fˣ) + algebraMap R F t := by
      rw [Units.val_div_eq_div_val, hd, add_div, div_self b.ne_zero, Units.val_one,
        map_mul, map_pow, hv', hu, pow_succ', div_mul_eq_mul_div]
    have h := principal_ratio_of_sum J (maximal_mul_ne_top I) (Subgroup.one_mem _) ht et
    rw [one_div, inv_div] at h
    exact principal_mono _ Ideal.mul_le_right h

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem exists_uniformizer_of_div {π : R} (hπ : Irreducible π) {b : Fˣ}
    (hb : b / uniformizer F hπ ∈ U) :
    ∃ t : R, Irreducible t ∧ (b : F) = algebraMap R F t := by
  obtain ⟨u, _, e⟩ := (mem_principal _ _ _).mp hb
  refine ⟨π * u, (irreducible_mul_units u).mpr hπ, ?_⟩
  rw [map_mul, e, Units.val_div_eq_div_val]
  change (b : F) = algebraMap R F π * ((b : F) / algebraMap R F π)
  exact (mul_div_cancel₀ _ (uniformizer F hπ).ne_zero).symm

end AlgebraicGeometry.RingMilnor.DVR
