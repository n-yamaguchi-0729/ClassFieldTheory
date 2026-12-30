/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.Model
public import Nyll.SchemeTheory.Cycles.Zero.ChowDegree
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncPrincipalDegreeEqZero
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Models.Rational.ProjectiveLineRatFuncModel

/-! # Injectivity of degree on a rational curve over any field -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry Stacks.Chow
open AlgebraicCurve.RationalFunctionField

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {k : Type u} [Field k] (M : CurveModel k (RatFunc k))

/-- Every class is an integral multiple of the class over the infinite place.
In particular the ground field need not be algebraically closed or perfect. -/
theorem classOf_eq_degree_smul_infty [DecidableEq (RatFunc k)] (a : ZeroCycle M.C) :
    ChowZero.classOf M.toBase a = Divisor.degree (M.zeroCycleEquivDivisor a) •
      ChowZero.classOf M.toBase (ZeroCycle.point (M.placeEquiv.symm (placeInfty k))) := by
  let x := M.placeEquiv.symm (placeInfty k)
  let n := Divisor.degree (M.zeroCycleEquivDivisor a)
  have hx : M.placeOfPoint x = placeInfty k := M.placeEquiv.apply_symm_apply _
  have hn : Divisor.degree (M.zeroCycleEquivDivisor (a - n • ZeroCycle.point x)) = 0 := by
    rw [map_sub, map_zsmul, zeroCycleEquivDivisor_point, hx, map_sub, map_zsmul,
      Divisor.degree_single, deg_placeInfty, Nat.cast_one, one_mul, smul_eq_mul, mul_one]
    exact sub_self n
  have he := M.classOf_zero_of_principal _ (isPrincipal_of_degree_eq_zero _ hn)
  rw [map_sub, map_zsmul, sub_eq_zero] at he
  exact he

/-- Positive degree of a single generator and principality of all divisors
of degree zero suffice for injectivity of scheme-theoretic degree. -/
theorem degree_injective_ratFunc : Function.Injective (ChowZero.degree M.toBase) := by
  classical
  have := LocallyOfFiniteType.jacobsonSpace M.toBase
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨b, rfl⟩ := ChowZero.classOf_surjective M.toBase a
  let x := M.placeEquiv.symm (placeInfty k)
  have hpos : 0 < M.toBase.residueDegree x.val := M.toBase.residueDegree_pos_of_closed x
  rw [M.classOf_eq_degree_smul_infty] at ha ⊢
  rw [map_zsmul, ChowZero.degree_classOf, ZeroCycle.degree_point, smul_eq_mul] at ha
  have h := (mul_eq_zero.mp ha).resolve_right (Int.ofNat_ne_zero.mpr hpos.ne')
  rw [h, zero_zsmul]

/-- In particular this holds for the scheme projective line with its usual structure map. -/
theorem degree_injective_projectiveLine (k : Type u) [Field k] :
    Function.Injective (ChowZero.degree (ProjSpace.π k 1)) :=
  (ProjSpace.projectiveLineRatFuncModel k).degree_injective_ratFunc

end AlgebraicCurve.CurveModel
