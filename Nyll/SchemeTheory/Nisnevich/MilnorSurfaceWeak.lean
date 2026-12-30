/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportApproximation
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.WeakApproximation

/-! # Simultaneous approximation by a common fractional unit

Give each of a finite family of discrete valuation rings in one field
an independent nonzero ideal. Weak approximation for valuations yields
a single fractional unit with the specified multiplicative congruences.
-/

@[expose] public section

noncomputable section

universe u v

open IsLocalRing ValuationTheory.DiscreteValuationField

namespace AlgebraicGeometry.RingMilnor.DVR

section One

variable (A F : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]

/-- A fraction field with the normalized discrete valuation of the given ring. -/
def fractionDVF : DVF.{u, 0} F :=
  ⟨WithZero (Multiplicative ℤ), (IsDiscreteValuationRing.maximalIdeal A).valuation F⟩

variable {A F}

theorem maximal_mul_ne_bot {J : Ideal A} (hJ : J ≠ ⊥) : maximalIdeal A * J ≠ ⊥ :=
  Ideal.mul_eq_bot.not.mpr (not_or.mpr ⟨IsDiscreteValuationRing.not_a_field _, hJ⟩)

theorem maximal_mul_ne_top (J : Ideal A) : maximalIdeal A * J ≠ ⊤ :=
  ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top Ideal.mul_le_left

/-- The error from a valuation ball is a multiplicative error in the desired ideal. -/
theorem exists_unit_of_sub_lt {J : Ideal A} {t : A} (ht : t ∈ maximalIdeal A * J)
    (a : Fˣ) (x : F)
    (h : (fractionDVF A F).valuation (x - a) <
      (fractionDVF A F).valuation ((a : F) * algebraMap A F t)) :
    ∃ b : Aˣ, (b : A) - 1 ∈ J ∧ algebraMap A F (b : A) = x / (a : F) := by
  let v := (fractionDVF A F).valuation
  let r := (a : F) * algebraMap A F t
  have hr : 0 < v r := lt_of_le_of_lt zero_le h
  have hr' : r ≠ 0 := fun he => hr.ne' (by rw [he, map_zero])
  have hq : v ((x - a) / r) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hr]
    exact h.le
  obtain ⟨z, hz⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := A) hq
  have hu : IsUnit (1 + z * t) := isUnit_of_mem_nonunits_one_sub_self _
    (show 1 - (1 + z * t) ∈ maximalIdeal A by
      rw [← neg_sub, add_sub_cancel_left]
      exact (maximalIdeal A).neg_mem (Ideal.mul_mem_left _ _ (Ideal.mul_le_left ht)))
  refine ⟨hu.unit, ?_, ?_⟩
  · rw [hu.unit_spec, add_sub_cancel_left]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_le_right ht)
  · rw [hu.unit_spec, map_add, map_one, map_mul, hz, eq_div_iff a.ne_zero, add_mul, one_mul,
      mul_assoc, mul_comm (algebraMap A F t)]
    exact (congrArg ((a : F) + ·) (div_mul_cancel₀ (x - a) hr')).trans
      (add_sub_cancel _ _)

end One

variable {ι : Type v} [Finite ι] (A : ι → Type u) (F : Type u)
    [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)] [∀ i, IsDiscreteValuationRing (A i)]
    [Field F] [∀ i, Algebra (A i) F] [∀ i, IsFractionRing (A i) F]
    (hA : Pairwise fun i j =>
      ¬ (fractionDVF (A i) F).valuation.IsEquiv (fractionDVF (A j) F).valuation)

include hA in
/-- Multiplicative weak approximation for a finite family of inequivalent valuations. -/
theorem exists_forall_div_mem_principal (J : ∀ i, Ideal (A i)) (hJ : ∀ i, J i ≠ ⊥)
    (a : ι → Fˣ) :
    ∃ x : Fˣ, ∀ i, x / a i ∈ principal F (J i) := by
  by_cases hι : Nonempty ι
  · have ht (i : ι) : ∃ t : A i, t ∈ maximalIdeal (A i) * J i ∧ t ≠ 0 := by
      obtain ⟨t, ht⟩ := Submodule.nonzero_mem_of_bot_lt
        (bot_lt_iff_ne_bot.mpr (maximal_mul_ne_bot (hJ i)))
      exact ⟨t, t.property, fun h => ht (Subtype.ext h)⟩
    choose t ht ht0 using ht
    obtain ⟨x, hx⟩ := DVF.exists_forall_valuation_sub_lt
      (fun i => fractionDVF (A i) F) hA (fun i => (a i : F))
      (fun i => (a i : F) * algebraMap (A i) F (t i)) (fun i =>
        mul_ne_zero (a i).ne_zero
          ((map_ne_zero_iff _ (IsFractionRing.injective (A i) F)).mpr (ht0 i)))
    have h (i : ι) := exists_unit_of_sub_lt (ht i) (a i) x (hx i)
    have hx0 : x ≠ 0 := by
      obtain ⟨i⟩ := hι
      obtain ⟨u, _, hu⟩ := h i
      intro he
      exact (u.isUnit.map (algebraMap (A i) F)).ne_zero (by rw [hu, he, zero_div])
    refine ⟨Units.mk0 x hx0, fun i => (mem_principal _ _ _).mpr ?_⟩
    rw [Units.val_div_eq_div_val]
    exact h i
  · exact ⟨1, fun i => (hι ⟨i⟩).elim⟩

end AlgebraicGeometry.RingMilnor.DVR
