/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.QuarticSurface.Equation
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic.Ring

/-! # The residue obstruction on every branch at the vertex -/

@[expose] public section

noncomputable section

open Polynomial
open scoped nonZeroDivisors

namespace Algebra.QuarticSurface

variable {R E : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [Field E]

private theorem common_factor (u v w : R) :
    ∃ a, (a = u ∨ a = v ∨ a = w) ∧ a ∣ u ∧ a ∣ v ∧ a ∣ w := by
  rcases ValuationRing.dvd_total u v with h | h
  · rcases ValuationRing.dvd_total u w with h' | h'
    · exact ⟨u, .inl rfl, dvd_refl _, h, h'⟩
    · exact ⟨w, .inr (.inr rfl), h', h'.trans h, dvd_refl _⟩
  · rcases ValuationRing.dvd_total v w with h' | h'
    · exact ⟨v, .inr (.inl rfl), h, dvd_refl _, h'⟩
    · exact ⟨w, .inr (.inr rfl), h'.trans h, h', dvd_refl _⟩

private theorem sum_squares (h : ¬ ∃ w : E, w ^ 2 = -1) (a b : E)
    (he : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · rw [hb, zero_pow (by decide : 2 ≠ 0), add_zero] at he
    exact ⟨eq_zero_of_pow_eq_zero he, hb⟩
  exfalso
  apply h
  refine ⟨a / b, ?_⟩
  rw [div_pow, eq_neg_of_add_eq_zero_left he, neg_div, div_self (pow_ne_zero _ hb)]

/-- Every nonconstant branch through the vertex has residue field containing
a square root of `-1`. The map to the field may include a residue extension. -/
theorem sqrt_neg_one_of_branch (f : Coord →+* R) (r : R →+* E)
    (hx : r (f x) = 0) (hy : r (f y) = 0) (hz : r (f z) = 0)
    (hn : ¬(f x = 0 ∧ f y = 0 ∧ f z = 0)) : ∃ w : E, w ^ 2 = -1 := by
  obtain ⟨a, ha, ⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ := common_factor (f x) (f y) (f z)
  have ha0 : a ≠ 0 := by
    intro he
    apply hn
    rw [hu, hv, hw, he, zero_mul, zero_mul, zero_mul]
    exact ⟨rfl, rfl, rfl⟩
  have hr : r a = 0 := by rcases ha with h | h | h <;> rw [h] <;> assumption
  have he : u ^ 4 + ((w ^ 2 + v ^ 2) ^ 2 + a * v ^ 5) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 ha0)
    rw [mul_zero]
    calc
      _ = (a * u) ^ 4 + (((a * w) ^ 2 + (a * v) ^ 2) ^ 2 + (a * v) ^ 5) := by ring
      _ = 0 := by
        rw [← hu, ← hv, ← hw, ← map_pow, ← map_pow, ← map_pow, ← map_pow,
          ← map_add, ← map_pow, ← map_add, ← map_add, relation, map_zero]
  by_contra h
  have hb := congrArg r he
  rw [map_add, map_pow, map_add, map_pow, map_add, map_pow, map_pow, map_mul, hr,
    zero_mul, add_zero, map_zero, show (4 : ℕ) = 2 * 2 from rfl, pow_mul] at hb
  obtain ⟨h₁, h₂⟩ := sum_squares h _ _ hb
  obtain ⟨h₃, h₄⟩ := sum_squares h _ _ h₂
  have h₀ (s : R) (hs : r s = 0) (has : a = a * s) : False := by
    have hs1 := mul_left_cancel₀ ha0 (show a * 1 = a * s by rw [mul_one]; exact has)
    exact one_ne_zero ((map_one r).symm.trans ((congrArg r hs1).trans hs))
  rcases ha with h | h | h
  · exact h₀ u (eq_zero_of_pow_eq_zero h₁) (h.trans hu)
  · exact h₀ v h₄ (h.trans hv)
  · exact h₀ w h₃ (h.trans hw)

end Algebra.QuarticSurface
