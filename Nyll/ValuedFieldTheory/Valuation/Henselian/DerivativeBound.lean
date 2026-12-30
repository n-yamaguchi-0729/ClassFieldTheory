/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Ring

/-! # A quantitative image bound for Henselian pairs

If the derivative at a point is `a`, the image of its translate by `a I`
contains the corresponding translate by `a² I`. Rescaling the unknown makes
the derivative a unit without cancelling `a`.
-/

public section

namespace ValuationTheory

open Polynomial

variable {R : Type*} [CommRing R] {I : Ideal R} [HenselianRing R I]

/-- Hensel lifting after a change of scale, valid also for nonunit derivatives. -/
theorem exists_eval_eq_add_derivative_sq_mul (P : R[X]) (r : R) {t : R} (ht : t ∈ I) :
    ∃ z ∈ I, P.eval (P.derivative.eval r * z + r) =
      P.eval r + P.derivative.eval r ^ 2 * t := by
  let a := P.derivative.eval r
  let Q := divX (divX (taylor r P))
  let F := X + X ^ 2 * Q.comp (C a * X) - C t
  have h₀ : F.eval 0 ∈ I := by
    simpa only [F, eval_sub, eval_add, eval_X, eval_mul, eval_pow, zero_pow (by decide : 2 ≠ 0),
      zero_mul, zero_add, eval_C, zero_sub] using I.neg_mem ht
  have h₁ : F.derivative.eval 0 = 1 := by
    simp only [F, derivative_sub, derivative_add, derivative_X, derivative_mul, derivative_pow,
      derivative_C, eval_add, eval_one, eval_mul, eval_pow, eval_X, eval_C,
      show (2 - 1 : ℕ) = 1 by decide, pow_one, zero_mul, mul_zero, add_zero, sub_zero,
      zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨z, hz, hzI⟩ := HenselianRing.exists_isRoot h₀ (by rw [h₁, map_one]; exact isUnit_one)
  rw [sub_zero] at hzI
  have he : z + z ^ 2 * Q.eval (a * z) = t := by
    simpa only [F, eval_sub, eval_add, eval_X, eval_mul, eval_pow, eval_comp, eval_C,
      sub_eq_zero] using IsRoot.def.mp hz
  refine ⟨z, hzI, ?_⟩
  rw [← taylor_eval, ← X_mul_divX_add (taylor r P),
    ← X_mul_divX_add (divX (taylor r P)), coeff_divX, taylor_coeff_one, taylor_coeff_zero]
  simp only [eval_add, eval_mul, eval_X, eval_C]
  change a * z * (a * z * Q.eval (a * z) + a) + P.eval r = P.eval r + a ^ 2 * t
  rw [← he]
  ring

/-- Any value in the derivative-square neighbourhood of `P(r)` is attained
at an argument congruent to `r` modulo the Henselian ideal. -/
theorem exists_eval_eq_of_sub_mem_derivative_sq (P : R[X]) (r : R) {y : R}
    (hy : y - P.eval r ∈ Ideal.span {P.derivative.eval r ^ 2} * I) :
    ∃ x, x - r ∈ I ∧ P.eval x = y := by
  obtain ⟨t, ht, he⟩ := Ideal.mem_span_singleton_mul.mp hy
  obtain ⟨z, hz, h⟩ := exists_eval_eq_add_derivative_sq_mul P r ht
  refine ⟨_, ?_, h.trans ?_⟩
  · rw [add_sub_cancel_right]
    exact I.mul_mem_left _ hz
  · rw [he, add_sub_cancel]

end ValuationTheory
