/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Normed.Field.Basic
import Nyll.SchemeTheory.RingTheory.NormIdentities
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Local lifting for norms on relatively algebraic elements

For a separable generator the norm along an affine line is a separable
polynomial. Choose a point where both the polynomial and its derivative
are nonzero. The inverse function theorem then lifts values near one.
Integrality of the coefficients descends the lift to the algebraic part. -/

public section

open Polynomial Filter Topology

namespace FunctionField.RayClass

variable {K V E : Type*} [Field K] [Infinite K]
    [NontriviallyNormedField V] [CompleteSpace V] [Algebra K V]
    [Field E] [Algebra K E] [Algebra V E] [IsScalarTower K V E] [FiniteDimensional V E]

omit [Infinite K] [CompleteSpace V] [FiniteDimensional V E] in
private theorem minpoly_coeff_integral {x : E} (hx : IsIntegral K x) (i : ℕ) :
    IsIntegral K ((minpoly V x).coeff i) := by
  apply Polynomial.isIntegral_coeff_of_dvd (minpoly K x) _ (minpoly.monic hx)
    (minpoly.monic (hx.tower_top : IsIntegral V x))
  apply minpoly.dvd
  rw [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq K V E).symm, minpoly.aeval]

omit [Algebra K E] [IsScalarTower K V E] [FiniteDimensional V E] [CompleteSpace V] in
private theorem eval_derivative_ne_zero {x : E} (hs : IsSeparable V x) :
    ∃ t : K, (minpoly V x).eval (algebraMap K V t) ≠ 0 ∧
      (derivative (minpoly V x)).eval (algebraMap K V t) ≠ 0 := by
  let P := minpoly V x
  have hd : derivative P ≠ 0 := by
    have h0 := (show P.Separable from hs).aeval_derivative_ne_zero (minpoly.aeval V x)
    exact fun h => h0 (h ▸ map_zero (aeval x))
  have hn : P * derivative P ≠ 0 := mul_ne_zero (minpoly.ne_zero hs.isIntegral) hd
  by_contra h
  apply hn
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective (algebraMap K V).injective).mono
  rintro _ ⟨a, rfl⟩
  change (P * derivative P).eval (algebraMap K V a) = 0
  rw [eval_mul, mul_eq_zero]
  by_contra ha
  exact h ⟨a, fun h' => ha (.inl h'), fun h' => ha (.inr h')⟩

/-- For any infinite subfield, if an algebraic element generates a
finite separable extension of a complete valued field, every sufficiently
small perturbation of one algebraic over the subfield is the norm of
an element still algebraic over that subfield. -/
theorem eventually_exists_integral_norm {x : E} (hi : IsIntegral K x) (hs : IsSeparable V x)
    (hd : (minpoly V x).natDegree = Module.finrank V E) :
    ∀ᶠ u : V in 𝓝 1, ∃ y : E,
      (IsIntegral K u → IsIntegral K y) ∧ Algebra.norm V y = u := by
  obtain ⟨t, ht, hd'⟩ := eval_derivative_ne_zero (K := K) hs
  let P := minpoly V x
  let a := algebraMap K V t
  let b := algebraMap V E a - x
  have hb : IsIntegral K b := (isIntegral_algebraMap.algebraMap).sub hi
  have hb' : Algebra.norm V b = P.eval a :=
    Algebra.norm_algebraMap_sub_eq_minpoly_eval x hd a
  have hb0 : b ≠ 0 := Algebra.norm_ne_zero_iff.mp (hb' ▸ ht)
  have hnb : IsIntegral K (P.eval a) := hb' ▸ Algebra.isIntegral_norm V hb
  have hnear : Tendsto (fun u : V => u * P.eval a) (𝓝 1) (𝓝 (P.eval a)) := by
    simpa only [id_eq, one_mul] using
      (continuous_id.tendsto (1 : V)).mul (tendsto_const_nhds (x := P.eval a))
  have hloc := (P.hasStrictDerivAt a).eventually_right_inverse hd'
  filter_upwards [hnear.eventually hloc] with u hu
  obtain ⟨z, hz⟩ : ∃ z, P.eval z = u * P.eval a := ⟨_, hu⟩
  refine ⟨(algebraMap V E z - x) / b, ?_, ?_⟩
  · intro ha
    have hz' : IsIntegral K z :=
      IsIntegral.of_aeval_monic_of_isIntegral_coeff (minpoly.monic hs.isIntegral)
        (minpoly.natDegree_pos hs.isIntegral).ne' (hz ▸ ha.mul hnb) (minpoly_coeff_integral hi)
    exact (hz'.algebraMap.sub hi).div hb
  apply mul_right_cancel₀ (show Algebra.norm V b ≠ 0 from Algebra.norm_ne_zero_iff.mpr hb0)
  rw [← map_mul, div_mul_cancel₀ _ hb0, Algebra.norm_algebraMap_sub_eq_minpoly_eval x hd, hb', hz]

end FunctionField.RayClass
