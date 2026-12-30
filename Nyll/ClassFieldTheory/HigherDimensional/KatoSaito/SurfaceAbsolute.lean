/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceOrder
public import Nyll.SchemeTheory.Nisnevich.CurvePrincipalChow
public import Mathlib.Data.Finsupp.ToDFinsupp

/-! # Coniveau on a regular arithmetic surface in cycle coordinates -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

variable {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    (hd : topologicalKrullDim X = 2)

open MilnorSupport RingMilnor
open scoped DirectSum

attribute [local instance] Scheme.smallNisnevichGrothendieck
    isIntegral_integralComponentAt Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable [IsNoetherian X] [IsNormal X] (hX : IsRegular X)

local notation "F" => absolute (symbolsFunctor 2) X
local notation "S" => ⨁ x : closedPoints X, PointH F x.val 2
local notation "δ" => coniveauDifferential F 1
local notation "V" c:max => integralComponentAt (Subtype.val c)
local notation "Z" c:max => Scheme.IdealSheafData.subscheme (V c)

open Classical in
/-- Identify the closed terms of the absolute Cousin complex with
cycles using the positive generator of every point group. -/
def closedCyclesEquiv : (S) ≃+ ZeroCycle X :=
  let e (x : closedPoints X) : PointH F x.val 2 ≃+ ℤ :=
    let := ((isRegular_iff_regular_stalks X).mp hX).2 x.val
    Puncture.pointOrder (coheight_closedPoint p hd x)
  (DirectSum.congrAddEquiv e).trans finsuppAddEquivDFinsupp.symm

theorem closedCyclesEquiv_apply (a : S) (x : closedPoints X) :
    let := ((isRegular_iff_regular_stalks X).mp hX).2 x.val
    closedCyclesEquiv p hd hX a x =
      Puncture.pointOrder (coheight_closedPoint p hd x) (a x) := by
  intro hr
  rfl

/-- The terms indexed by curves are precisely their rational functions. -/
def absoluteFunction (c : PointOne X) : PointH F c.val 1 ≃+ Additive (Z c).functionFieldˣ :=
  let := isDiscreteValuationRing_stalk_of_coheight_eq_one (coheight_curve hd c)
  (codimOneResidueEquiv c.val 1).trans (Puncture.curveFunction c.val)

variable [JacobsonSpace X]

open Classical in
theorem closedCyclesEquiv_differential (c : PointOne X) (a : PointH F c.val 1) :
    closedCyclesEquiv p hd hX (δ (DirectSum.of (fun q : PointOne X => PointH F q.val 1) c a)) =
      curvePrincipalCycle c (absoluteFunction hd c a) := by
  ext x
  let := ((isRegular_iff_regular_stalks X).mp hX).2 x.val
  rw [closedCyclesEquiv_apply]
  by_cases h : c.val ⤳ x.val
  · rw [curvePrincipalCycle_incident c _ x h]
    exact Puncture.pointOrder_eq_curveOrder (coheight_closedPoint p hd x) c h a
  · rw [curvePrincipalCycle_nonincident c _ x h]
    exact Puncture.pointOrder_nonincident (coheight_closedPoint p hd x) c h a

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
