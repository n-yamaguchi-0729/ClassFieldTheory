/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.Principal
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.NormalizationDescent

/-! # Birational pushforward of principal zero-cycles -/

public section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.ZeroCycle

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsCurve k p] (q : Y ⟶ Spec (.of k)) [IsCurve k q]

/-- Under a proper birational map of integral curves the pullback of a
nonzero rational function has principal divisor pushing forward to the
original divisor. No normality condition is imposed on the target. -/
theorem push_principal_of_birational (ν : Y ⟶ X) [IsDominant ν] [IsProper ν]
    (h : ν ≫ p = q) (hb : IsBirational ν) (f : X.functionField) (hf : f ≠ 0) :
    let := LocallyOfFiniteType.jacobsonSpace p
    push ν (principal q (dominantFunctionFieldMap ν f)) = principal p f := by
  intro jac
  have := QuasiCompact.compactSpace_of_compactSpace p
  have := QuasiCompact.compactSpace_of_compactSpace q
  let := (dominantFunctionFieldMap ν).toAlgebra
  have hbij : Function.Bijective (algebraMap X.functionField Y.functionField) :=
    bijective_dominantFunctionFieldMap_of_isBirational ν hb
  have hne := (map_ne_zero_iff _ hbij.1).mpr hf
  have he := properPushforward_principalDivisorCycle (fieldChowSituation k) q p
    (curve_dimension q) (curve_dimension p) ν h (algebraMap X.functionField Y.functionField f) hne
  rw [norm_algebraMap_of_bijective hbij f] at he
  change push ν (ofCycle (principalDivisorCycle (fieldChowSituation k) q
    (curve_dimension q) (algebraMap X.functionField Y.functionField f)).val) = _
  rw [← ofCycle_properPushforward (fieldChowSituation k) (fun _ _ ↦ rfl) q p ν h]
  exact congrArg (fun a ↦ ofCycle a.val) he

end AlgebraicGeometry.ZeroCycle
