/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.IntegerPrincipal

/-! # Proper pushforward of arithmetic principal divisors -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.ZeroCycle

attribute [local instance] jacobsonSpace_spec_uliftInt

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p]
    (hd : topologicalKrullDim X = 1)

/-- The norm formula on integral curves over the integers in closed-point
coordinates, with no regularity or separability assumption. -/
theorem push_integerPrincipal (ν : Y ⟶ X) [IsDominant ν] [IsProper ν]
    (hy : topologicalKrullDim Y = 1) (g : Y.functionField) (hg : g ≠ 0) :
    let := p.arithmetic_jacobson
    let := (dominantFunctionFieldMap ν).toAlgebra
    push ν (integerPrincipal (ν ≫ p) hy g) =
      integerPrincipal p hd (Algebra.norm X.functionField g) := by
  intro jac alg
  have := QuasiCompact.compactSpace_of_compactSpace p
  have := QuasiCompact.compactSpace_of_compactSpace ν
  have he := properPushforward_principalDivisorCycle integerChowSituation (ν ≫ p) p
    ((integer_delta_dimension_iff (ν ≫ p) 1).mpr hy) ((integer_delta_dimension_iff p 1).mpr hd)
    ν rfl g hg
  change push ν (ofCycle (principalDivisorCycle integerChowSituation (ν ≫ p)
    ((integer_delta_dimension_iff (ν ≫ p) 1).mpr hy) g).val) = _
  rw [← ofCycle_properPushforward integerChowSituation integer_dimension_zero (ν ≫ p) p ν rfl]
  exact congrArg (fun a ↦ ofCycle a.val) he

end AlgebraicGeometry.ZeroCycle
