/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ModulusDivisorsReduction
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorPoint

/-! # Single-place divisors and the normalized interior cycle -/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [HasPrincipalDivisors k K]
    {I : Type*} (v : I → Place k K) (m : Modulus k K) (hm : ∀ i, m (v i) = 0)

/-- Reduction of an interior point can be computed with any rational
uniformizer of the corresponding DVR, without choosing one in the completion. -/
theorem modulusReduction_point (i : I) (a : Kˣ) (ha : (v i).ord a.val = 1) :
    modulusReduction v m hm (openCurvePoint v i) =
      QuotientGroup.mk (modulusPoint m (v i) (QuotientGroup.mk a)) := by
  rw [openCurvePoint_eq v i _ ((IdeleGroup.localOrder_algebraMap (v i) a).trans ha)]
  apply (modulusRayEquiv m).injective
  rw [modulusRayEquiv_reduction, modulusRayEquiv_point]
  rfl

end FunctionField.RayClass
