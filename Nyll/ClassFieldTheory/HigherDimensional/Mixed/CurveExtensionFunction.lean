/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveExtensionFactor
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportComponentBranch

/-! # Rational classes on the completed curve

The map on function fields of the finite birational projection
identifies classes at the ambient point with rational functions
on the completed curve. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction

open KatoSaito Scheme.Nisnevich

variable {X T : Scheme.{u}} {U : X.Opens}
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsSeparated q] [LocallyOfFiniteType q]
    {p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ))}
    (C : ClosedCurve p) {m : CurveModel C.normalized}
    (r : CurveRestriction C.inclusion m)

open Stacks.Chow Order Scheme.Nisnevich.MilnorSupport

attribute [local instance] isIntegral_integralComponentAt

open RingMilnor Puncture

local notation "c" => curvePoint q C r
local notation "g" => curveProjection q C r
local notation "hg" => curveProjection_isBirational q C r
local notation "W" => Scheme.Hom.opensRange r.embedding

/-- The isomorphism of function fields induced by the projection. -/
def curveFieldEquiv :
    (integralComponentAt (c).val).subscheme.functionField ≃+* r.completion.functionField :=
  RingEquiv.ofBijective ((g).denseFieldMap (hg).isDominant.denseRange)
    (denseFieldMap_bijective_of_birational (g) (hg).isDominant.denseRange (hg))

theorem curveFieldEquiv_apply (a : (integralComponentAt (c).val).subscheme.functionField) :
    curveFieldEquiv q C r a = (g).denseFieldMap (hg).isDominant.denseRange a := rfl

/-- Degree-one classes on the divisor as functions on the completed curve. -/
def curveFunctionEquiv :
    K (X.residueField (c).val) 1 ≃+ K r.completion.functionField 1 :=
  (curveFunction (c).val).trans
    ((Units.mapEquiv (curveFieldEquiv q C r).toMulEquiv).toAdditive.trans
      (unitsEquiv _).symm)

theorem curveFunctionEquiv_apply (b : K (X.residueField (c).val) 1) :
    (unitsEquiv _ (curveFunctionEquiv q C r b)).toMul =
      normalizedComponentUnit (c).val (g) (hg) b := by
  rw [curveFunctionEquiv, AddEquiv.trans_apply, AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply]
  rfl

theorem curveFunctionEquiv_symm_apply (a : K r.completion.functionField 1) :
    normalizedComponentUnit (c).val (g) (hg) ((curveFunctionEquiv q C r).symm a) =
      (unitsEquiv _ a).toMul := by
  rw [← curveFunctionEquiv_apply, AddEquiv.apply_symm_apply]

theorem curveFunctionEquiv_map (b : K (X.residueField (c).val) 1) :
    curveFunctionEquiv q C r b =
      RingMilnor.map ((g).denseFieldMap (hg).isDominant.denseRange) 1
        ((unitsEquiv _).symm (curveFunction (c).val b)) := by
  apply (unitsEquiv _).injective
  rw [curveFunctionEquiv, AddEquiv.trans_apply, AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply]
  have h := DFunLike.congr_fun
    (map_toUnits ((g).denseFieldMap (hg).isDominant.denseRange))
    ((unitsEquiv _).symm (curveFunction (c).val b))
  let k := (g).denseFieldMap (hg).isDominant.denseRange
  let t := (unitsEquiv _).symm (curveFunction (c).val b)
  change unitsEquiv _ (RingMilnor.map k 1 t) =
    (Units.map k.toMonoidHom).toAdditive (unitsEquiv _ t) at h
  unfold t at h
  rw [AddEquiv.apply_symm_apply] at h
  exact h.symm

end HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction
