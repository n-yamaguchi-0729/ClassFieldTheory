/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceDimension
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InteriorMoving
public import Nyll.SchemeTheory.Nisnevich.PunctureCurveOrder
public import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Regular

/-! # The absolute and relative interior coordinates on an arithmetic surface -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

variable {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    (hd : topologicalKrullDim X = 2)

open CategoryTheory.Limits RingMilnor

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    {U : X.Opens} (hU : IsRegular U.toScheme)

local notation "y" x:max => Scheme.Hom.onClosedPoints (Scheme.Opens.ι U) x
local notation "A" => absolute (symbolsFunctor 2) X

include hU in
omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNormal X] [JacobsonSpace X] in
theorem regular_stalk (x : closedPoints U.toScheme) :
    IsRegularLocalRing (X.presheaf.stalk (U.ι x.val)) :=
  (isRegularLocalRing_stalk_iff_of_isOpenImmersion U.ι x.val).mp
    (((isRegular_iff_regular_stalks _).mp hU).2 _)

/-- A degree at every interior closed point, normalized to send the
class of a regular flag to one, independently of the chosen modulus. -/
def pointDegree (x : closedPoints U.toScheme) : InteriorPointH x 2 ≃+ ℤ :=
  let := regular_stalk hU x
  Puncture.pointOrder (coheight_closedPoint p hd (y x))

variable (I : Modulus U)

local notation "F" => relativeMilnor I.val 2
local notation "ι" => kernel.ι (reduce (symbolsFunctor 2) I.val)
local notation "e" => pointDegree p hd hU

open scoped DirectSum in
theorem interiorCoordinate_differential (x : closedPoints U.toScheme)
    (a : ⨁ c : PointOne X, PointH F c.val 1) :
    interiorCoordinate e I x (coniveauDifferential F 1 a (y x)) =
      e x (coniveauDifferential A 1 (curveSumMap ι 1 a) (y x)) := by
  rw [← coniveauDifferential_natural]
  rfl

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
