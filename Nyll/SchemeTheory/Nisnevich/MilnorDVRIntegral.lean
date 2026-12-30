/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTameReduction
public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceLocal

/-! # Integral symbols and the maximal-ideal congruence

A symbol beginning with a uniformizer is integral if one entry in its
unit tail reduces to one. In depth one this is the Steinberg relation.
At greater depth multiply the entry by a depth-one unit and subtract the
corresponding symbol. This also works over the residue field of two elements.
-/

public section

universe u

namespace AlgebraicGeometry.RingMilnor.DVR

open IsDiscreteValuationRing IsLocalRing Function

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    {π : R} (hπ : Irreducible π) {n : ℕ}

local notation "M" => RingMilnor.map (algebraMap R F)
local notation "U" => unitInField R F
local notation "P" => uniformizer F hπ

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem integral_of_depth_one (a : Fin n → Rˣ) (i : Fin n)
    (s : Rˣ) (hs : 1 - (a i : R) = π * s) :
    prepend P (M n (symbol a)) ∈ (M (n + 1)).range := by
  have h : prepend (P * U s) (symbol (U ∘ a)) = 0 := by
    rw [prepend_symbol]
    apply symbol_steinberg _ 0 i.succ (Fin.succ_ne_zero _).symm
    rw [Fin.cons_zero, Fin.cons_succ, Units.val_mul]
    change algebraMap R F π * algebraMap R F (s : R) + algebraMap R F (a i : R) = 1
    rw [← map_mul, ← map_add, ← hs, sub_add_cancel, map_one]
  rw [prepend_mul, prepend_unit_symbol] at h
  refine ⟨-symbol (Fin.cons s a), ?_⟩
  rw [map_neg, map_symbol, map_symbol]
  exact (eq_neg_of_add_eq_zero_left h).symm

/-- A uniformizer next to a principal unit can be replaced by a sum of
integral symbols, even when the principal unit has arbitrary depth. -/
theorem integral_of_principal_unit (a : Fin n → Rˣ) (i : Fin n)
    (hi : (a i : R) - 1 ∈ maximalIdeal R) :
    prepend P (M n (symbol a)) ∈ (M (n + 1)).range := by
  have hh : 1 - (a i : R) ∈ maximalIdeal R := by
    simpa only [neg_sub] using (maximalIdeal R).neg_mem hi
  rw [(irreducible_iff_uniformizer _).mp hπ, Ideal.mem_span_singleton] at hh
  obtain ⟨s, hs⟩ := hh
  by_cases h : IsUnit s
  · exact integral_of_depth_one F hπ a i h.unit hs
  have hπ₀ : residue R π = 0 :=
    not_ne_iff.mp (mt (residue_ne_zero_iff_isUnit π).mp hπ.not_isUnit)
  have hs₀ : residue R s = 0 := not_ne_iff.mp (mt (residue_ne_zero_iff_isUnit s).mp h)
  have hb : IsUnit (1 - π) := by
    rw [← residue_ne_zero_iff_isUnit, map_sub, map_one, hπ₀, sub_zero]
    exact one_ne_zero
  have hc : IsUnit (s + (a i : R)) := by
    rw [← residue_ne_zero_iff_isUnit, map_add, hs₀, zero_add, residue_ne_zero_iff_isUnit]
    exact (a i).isUnit
  let b := hb.unit
  have h₁ := integral_of_depth_one F hπ (update a i b) i 1 (by
    rw [update_self]
    change 1 - (1 - π) = π * 1
    rw [sub_sub_cancel, mul_one])
  have h₂ := integral_of_depth_one F hπ (update a i (a i * b)) i hc.unit (by
    rw [update_self, Units.val_mul]
    change 1 - (a i : R) * (1 - π) = π * (s + (a i : R))
    rw [mul_sub, mul_one, sub_sub_eq_add_sub, ← sub_add_eq_add_sub, mul_add, ← hs, mul_comm π])
  rw [symbol_mul, update_eq_self, map_add, map_add] at h₂
  exact ((M (n + 1)).range.add_mem_cancel_right h₁).mp h₂

/-- Multiplication by a uniformizer maps the kernel of reduction into
the image of the integral Milnor group. -/
theorem prepend_map_mem_range_of_reduction_zero (x : K R n)
    (hx : RingMilnor.map (residue R) n x = 0) :
    prepend P (M n x) ∈ (M (n + 1)).range := by
  have hc : x ∈ congruence (maximalIdeal R) n := by
    rw [← ker_map_quotient _ _ (maximalIdeal.isMaximal R).ne_top]
    exact hx
  let H := (M (n + 1)).range.comap ((prepend P).comp (M n))
  have hh : congruence (maximalIdeal R) n ≤ H :=
    (congruence_le_iff _ _).mpr (integral_of_principal_unit F hπ)
  exact hh hc

end AlgebraicGeometry.RingMilnor.DVR
