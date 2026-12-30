/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceWeak

/-! # Simultaneous approximation of Steinberg pairs

Control the two multiplicative errors by clearing the denominator of their ratio.
The valuations are allowed to have different characteristics on their residue fields.
-/

@[expose] public section

noncomputable section

universe u v w

open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.DVR

section One

variable {R F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F]

/-- If the first entry varies in a small enough multiplicative neighbourhood, so does
the second entry of a Steinberg pair. -/
theorem exists_complement_depth (I : Ideal R) (hI : I ≠ ⊥)
    (a b : Fˣ) (hab : (a : F) + b = 1) :
    ∃ J : Ideal R, J ≠ ⊥ ∧ J ≤ I ∧ ∀ x : Fˣ, x / a ∈ principal F J →
      ∃ y : Fˣ, (x : F) + y = 1 ∧ y / b ∈ principal F I := by
  let L := maximalIdeal R * I
  obtain ⟨r, s, hs, he⟩ := IsFractionRing.div_surjective R ((a : F) / b)
  have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
  have hm : algebraMap R F s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hs0
  refine ⟨Ideal.span {s} * L, ?_, Ideal.mul_le_right.trans Ideal.mul_le_right, ?_⟩
  · exact Ideal.mul_eq_bot.not.mpr (not_or.mpr
      ⟨Ideal.span_singleton_eq_bot.not.mpr hs0, maximal_mul_ne_bot hI⟩)
  intro x hx
  obtain ⟨u, hu, hux⟩ := (mem_principal _ _ _).mp hx
  rw [Ideal.mem_span_singleton_mul] at hu
  obtain ⟨z, hz, hez⟩ := hu
  have hv : IsUnit (1 - r * z) := isUnit_of_mem_nonunits_one_sub_self _ (by
    rw [sub_sub_cancel]
    exact (maximalIdeal R).mul_mem_left r (Ideal.mul_le_left hz))
  let v := unitInField R F hv.unit
  refine ⟨v * b, ?_, ?_⟩
  · have h₁ : algebraMap R F r * (b : F) = (a : F) * algebraMap R F s := by
      exact (div_eq_div_iff hm b.ne_zero).mp he
    have h₂ : (x : F) = (algebraMap R F s * algebraMap R F z + 1) * (a : F) := by
      rw [← map_mul, hez, map_sub, map_one, sub_add_cancel, hux, Units.val_div_eq_div_val,
        div_mul_cancel₀ _ a.ne_zero]
    rw [Units.val_mul, show (v : F) = algebraMap R F (1 - r * z) from rfl,
      map_sub, map_one, map_mul, h₂, add_mul, one_mul, sub_mul, one_mul,
      mul_right_comm _ _ (b : F), h₁, mul_comm _ (a : F), mul_assoc, add_comm _ (a : F),
      add_assoc, add_comm _ (_ - _), sub_add_cancel, hab]
  · rw [mul_div_cancel_right]
    exact (mem_principal _ _ _).mpr ⟨hv.unit, by
      rw [hv.unit_spec, sub_right_comm, sub_self, zero_sub]
      exact I.neg_mem (I.mul_mem_left _ (Ideal.mul_le_right hz)), rfl⟩

end One

variable {ι : Type v} [Finite ι] (A : ι → Type u) (F : Type u)
    [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)] [∀ i, IsDiscreteValuationRing (A i)]
    [Field F] [∀ i, Algebra (A i) F] [∀ i, IsFractionRing (A i) F]
    (hA : Pairwise fun i j =>
      ¬ (fractionDVF (A i) F).valuation.IsEquiv (fractionDVF (A j) F).valuation)

include hA in
/-- Weak approximation respecting the Steinberg equation. -/
theorem exists_steinberg_pair [Nonempty ι] (J : ∀ i, Ideal (A i)) (hJ : ∀ i, J i ≠ ⊥)
    (a b : ι → Fˣ) (hab : ∀ i, (a i : F) + b i = 1) :
    ∃ x y : Fˣ, (x : F) + y = 1 ∧ (∀ i, x / a i ∈ principal F (J i)) ∧
      ∀ i, y / b i ∈ principal F (J i) := by
  choose L hL hle h using fun i => exists_complement_depth (J i) (hJ i) (a i) (b i) (hab i)
  obtain ⟨x, hx⟩ := exists_forall_div_mem_principal A F hA L hL a
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨y, hy, _⟩ := h i x (hx i)
  refine ⟨x, y, hy, fun j => principal_mono F (hle j) (hx j), fun j => ?_⟩
  obtain ⟨z, hz, h'⟩ := h j x (hx j)
  rwa [show y = z from Units.ext (add_left_cancel (hy.trans hz.symm))]

end AlgebraicGeometry.RingMilnor.DVR
