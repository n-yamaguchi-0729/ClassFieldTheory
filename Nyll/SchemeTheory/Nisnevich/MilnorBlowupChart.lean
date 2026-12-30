/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceEtaleFlag
public import StacksFrontier.RingTheory.Nagata.Universes
public import Mathlib.RingTheory.AdjoinRoot

/-! # The affine chart of the point blow-up given by a regular flag -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Polynomial

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

variable (a : ParameterFlag R)

/-- The opposite chart is defined by reversing the two parameters. -/
def reverse [IsLocalRing R] (hd : ringKrullDim R = 2) : ParameterFlag R :=
  ParameterFlag.ofPair hd a.s a.t (a.maximalIdeal_eq.trans (sup_comm _ _))

/-- The equation for the chart on which the first parameter divides the second. -/
def relation : R[X] := C a.t * X - C a.s

/-- The affine chart of the blow-up with coordinate `s / t`. -/
abbrev Chart := AdjoinRoot (relation a)

/-- The coordinate `s / t`. -/
abbrev ratio : Chart a := AdjoinRoot.root (relation a)

/-- Equation of the exceptional divisor in the chart. -/
abbrev exceptional : Chart a := algebraMap R (Chart a) a.t

theorem degree_relation : (relation a).degree = 1 := by
  have ht := a.ht.ne_zero
  unfold relation
  compute_degree!

theorem rel_irreducible : Irreducible (relation a) := by
  rw [relation, sub_eq_add_neg, ← map_neg]
  apply irreducible_C_mul_X_add_C a.ht.ne_zero
  exact a.ht.irreducible.isRelPrime_iff_not_dvd.mpr
    (dvd_neg.not.mpr (Ideal.mem_span_singleton.not.mp a.s_notMem))

theorem chart_injective : Function.Injective (algebraMap R (Chart a)) :=
  AdjoinRoot.of.injective_of_degree_ne_zero ((degree_relation a).trans_ne one_ne_zero)

theorem exceptional_ne_zero : exceptional a ≠ 0 :=
  map_ne_zero_of_mem_nonZeroDivisors _ (chart_injective a)
    (mem_nonZeroDivisors_iff_ne_zero.mpr a.ht.ne_zero)

theorem ratio_spec : exceptional a * ratio a = algebraMap R (Chart a) a.s := by
  have h := AdjoinRoot.eval₂_root (relation a)
  rw [show relation a = C a.t * X - C a.s from rfl, eval₂_sub, eval₂_mul,
    eval₂_C, eval₂_X, eval₂_C, sub_eq_zero] at h
  exact h

theorem chart_domain [UniqueFactorizationMonoid R] : IsDomain (Chart a) :=
  AdjoinRoot.isDomain_of_prime (irreducible_iff_prime.mp (rel_irreducible a))

theorem chart_nagata [IsNagataRing R] : IsNagataRing (Chart a) :=
  IsNagataRing.of_finiteType (inferInstance : IsNagataRing R)

/-- Clearing a denominator on this chart needs only powers of the first parameter. -/
theorem chart_clear (b : Chart a) :
    ∃ (n : ℕ) (u : R), exceptional a ^ n * b = algebraMap R (Chart a) u := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective b
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨n, u, hu⟩ := hp
    obtain ⟨m, v, hv⟩ := hq
    refine ⟨n + m, a.t ^ m * u + a.t ^ n * v, ?_⟩
    rw [map_add, mul_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hu, ← hv, pow_add]
    unfold exceptional
    ring
  | monomial n u =>
    refine ⟨n, u * a.s ^ n, ?_⟩
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      map_mul, map_pow, ← ratio_spec, mul_pow]
    change exceptional a ^ n * (algebraMap R (Chart a) u * ratio a ^ n) = _
    ring

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup
