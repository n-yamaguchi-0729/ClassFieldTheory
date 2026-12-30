/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.OverField
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.CurveDeltaDimension
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSectionIndependence

/-! # Principal zero-cycles on integral curves -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.ZeroCycle

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsCurve k p]

/-- A curve over a field has delta-dimension one for the field Chow situation. -/
theorem curve_dimension :
    schemeDeltaDimension (fieldChowSituation k) p = ((1 : ℤ) : EInt) :=
  schemeDeltaDimension_fieldChowSituation_eq_of_topologicalKrullDim_eq (n := 1) p
    (IsCurve.topologicalKrullDim_eq_one (k := k) (f := p))

/-- Principal divisors in closed-point coordinates. This uses the local length
definition of order and also applies to singular curves. -/
def principal (f : X.functionField) : ZeroCycle X :=
  let := QuasiCompact.compactSpace_of_compactSpace p
  ofCycle (principalDivisorCycle (fieldChowSituation k) p (curve_dimension p) f).val

/-- At each closed point the coefficient is the order of vanishing. -/
theorem principal_apply (f : X.functionField) (x : closedPoints X) :
    let := LocallyOfFiniteType.isLocallyNoetherian p
    principal p f x = X.ord f x.val :=
  rfl

/-- Under the identification with Stacks cycles the original principal
divisor is recovered. -/
theorem equiv_principal [CompactSpace X] (f : X.functionField) :
    equiv (fieldChowSituation k) (fun _ _ ↦ rfl) p (principal p f) =
      principalDivisorCycle (fieldChowSituation k) p (curve_dimension p) f :=
  (equiv (fieldChowSituation k) (fun _ _ ↦ rfl) p).apply_symm_apply _

/-- A principal divisor represents zero in the Chow group of the curve. -/
theorem classOf_principal {f : X.functionField} (hf : f ≠ 0) :
    ChowZero.classOf p (principal p f) = 0 := by
  have := QuasiCompact.compactSpace_of_compactSpace p
  have := LocallyOfFiniteType.isLocallyNoetherian p
  apply (toChow_eq_zero_iff (fieldChowSituation k) (fun _ _ ↦ rfl) p _).mpr
  rw [equiv_principal]
  exact isRationallyEquivalentToZero_principalDivisorCycle (fieldChowSituation k) p
    (curve_dimension p) hf

end AlgebraicGeometry.ZeroCycle
