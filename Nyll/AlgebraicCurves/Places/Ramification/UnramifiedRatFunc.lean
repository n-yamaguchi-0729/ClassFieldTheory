/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Places.Ramification.FinsumRamificationIndexRatFuncSubOneEq

/-! # Unramified extensions of the rational function field -/

public section

universe u v

namespace AlgebraicCurve.RationalFunctionField

variable {k : Type u} [Field k] [IsAlgClosed k]
    {F : Type v} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
    [Algebra.IsSeparable (RatFunc k) F]

/-- In arbitrary characteristic an everywhere unramified finite separable
extension of the rational function field over an algebraically closed field
has degree one, by Riemann–Hurwitz. -/
theorem finrank_eq_one_of_unramified
    (h : ∀ w : Place k F, w.ramificationIndex (RatFunc k) = 1) :
    Module.finrank (RatFunc k) F = 1 := by
  have ht (w : Place k F) : (w.ramificationIndex (RatFunc k) : k) ≠ 0 := by
    rw [h w, Nat.cast_one]
    exact one_ne_zero
  have hr := finsum_ramificationIndex_ratFunc_sub_one_eq_of_tame (F := F) ht
  simp only [h, Nat.cast_one, sub_self, finsum_zero] at hr
  have hp : 0 < Module.finrank (RatFunc k) F := Module.finrank_pos
  omega

end AlgebraicCurve.RationalFunctionField
