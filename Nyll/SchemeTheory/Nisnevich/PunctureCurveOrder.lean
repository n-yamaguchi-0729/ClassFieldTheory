/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureIntegralComponent
public import Nyll.SchemeTheory.Nisnevich.PuncturePointOrder

/-! # The geometric order of the coniveau differential

The integer at a closed point of a regular surface is the order of
the rational function on the reduced integral curve, including
when the curve is singular there. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open MilnorSupport

variable {S T : Finset (closedPoints X)} {z : closedPoints X}

open scoped DirectSum
open Stacks.Chow RingMilnor RingMilnor.Surface

attribute [local instance] IsNormal.stalk_normal

variable [IsIntegral X] [IsNoetherian X] [IsNormal X]
    (hd : coheight z.val = 2) [IsRegularLocalRing (X.presheaf.stalk z.val)]
    (p : PointOne X)

local notation "M" => absolute (symbolsFunctor 2) X
local notation "R" => X.presheaf.stalk z.val

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

omit [IsNormal X] [IsRegularLocalRing (X.presheaf.stalk z.val)] in
theorem Branch.branchOrder_unitOfPrime (h : ringKrullDim (R) = 2)
    (w : Branch z.val) (r : HeightOnePrime (R))
    (e : heightOnePrimeEquivCoheightOneGenerization z.val r = w)
    (b : K (X.residueField w.val) 1) :
    branchOrder h r (w.unitOfPrime r e b) =
      (integralComponentAt w.val).subscheme.ord (curveFunction w.val b).toMul
        ⟨z.val, w.property.1.mem_closure⟩ := by
  subst w
  exact branchOrder_stalkBranchEquiv z.val r h b

variable (hp : p.val ⤳ z.val)

local notation "q" => incident hd p hp

open Classical in
theorem pointOrder_eq_curveOrder (a : PointH (M) p.val 1) :
    letI := (q).dvr
    pointOrder hd (coniveauDifferential (M) 1
      (DirectSum.of (fun r : PointOne X => PointH (M) r.val 1) p a) z) =
      (integralComponentAt p.val).subscheme.ord
        (curveFunction p.val (codimOneResidueEquiv p.val 1 a)).toMul
        ⟨z.val, hp.mem_closure⟩ := by
  let := (q).dvr
  exact (pointOrder_coniveauDifferential hd p hp a).trans
    ((q).branchOrder_unitOfPrime (dim_two_iff.mpr hd) (q).prime (q).point_prime
      (codimOneResidueEquiv p.val 1 a))

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
