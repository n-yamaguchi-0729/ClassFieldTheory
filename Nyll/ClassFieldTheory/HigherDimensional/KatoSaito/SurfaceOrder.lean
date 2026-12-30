/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfacePoint
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDivisorForget

/-! # Multiplicities of coniveau relations on the interior of a surface -/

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

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable (I : Modulus U)

open MilnorSupport
open scoped DirectSum

local notation "F" => relativeMilnor I.val 2
local notation "ι" => kernel.ι (reduce (symbolsFunctor 2) I.val)
local notation "e" => pointDegree p hd hU
local notation "Z" c:max => Scheme.IdealSheafData.subscheme (integralComponentAt (Subtype.val c))

/-- Forget the modulus in codimension one and take the residue as
a rational function on the closed integral curve. -/
def relativeFunction (c : PointOne X) :
    PointH F c.val 1 →+ Additive (Z c).functionFieldˣ :=
  let := isDiscreteValuationRing_stalk_of_coheight_eq_one (coheight_curve hd c)
  (Puncture.curveFunction c.val).toAddMonoidHom.comp
    ((codimOneResidueEquiv c.val 1).toAddMonoidHom.comp (pointMap ι c.val 1))

omit [JacobsonSpace X] in
theorem relativeFunction_surjective (hi : genericPoint X ∉ I.val.support) (c : PointOne X) :
    Function.Surjective (relativeFunction hd I c) := by
  let := isDiscreteValuationRing_stalk_of_coheight_eq_one (coheight_curve hd c)
  exact (Puncture.curveFunction c.val).surjective.comp
    ((codimOneResidueEquiv c.val 1).surjective.comp (codimOne_forget_surjective I.val hi c.val 1))

variable (c : PointOne X) (a : PointH (relativeMilnor I.val 2) c.val 1)
    (x : closedPoints U.toScheme)

local notation "δ" => coniveauDifferential F 1

open Classical in
theorem interiorCoordinate_of_incident (h : c.val ⤳ (y x).val) :
    interiorCoordinate e I x
      (δ (DirectSum.of (fun r : PointOne X => PointH F r.val 1) c a) (y x)) =
      (Z c).ord (relativeFunction hd I c a).toMul ⟨(y x).val, h.mem_closure⟩ := by
  let : IsRegularLocalRing (X.presheaf.stalk (y x).val) := regular_stalk hU x
  rw [interiorCoordinate_differential, curveSumMap_of]
  exact Puncture.pointOrder_eq_curveOrder (coheight_closedPoint p hd (y x)) c h _

open Classical in
theorem interiorCoordinate_of_nonincident (h : ¬ c.val ⤳ (y x).val) :
    interiorCoordinate e I x
      (δ (DirectSum.of (fun r : PointOne X => PointH F r.val 1) c a) (y x)) = 0 := by
  let : IsRegularLocalRing (X.presheaf.stalk (y x).val) := regular_stalk hU x
  rw [interiorCoordinate_differential, curveSumMap_of]
  exact Puncture.pointOrder_nonincident (coheight_closedPoint p hd (y x)) c h _

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
