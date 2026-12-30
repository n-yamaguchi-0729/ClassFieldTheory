/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.CurveRelative
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormal

/-! # Relative Milnor residues away from the modulus -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support CategoryTheory.Limits

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor Order

variable {X : Scheme.{u}}

variable [IsIntegral X] [IsNoetherian X] [IsNormal X]
    (hd : height (genericPoint X) = 1) (I : X.IdealSheafData)
    (hi : genericPoint X ∉ I.support) (x : closedPoints X)
    (hx : x.val ∉ I.support) (n : ℕ)

local notation "F" => absolute (symbolsFunctor (n + 1)) X
local notation "G" => relative (symbolsFunctor (n + 1)) I
local notation "ι" => kernel.ι (reduce (symbolsFunctor (n + 1)) I)

/-- Off the modulus, the local group is the ordinary residue group. -/
def relativeInteriorEquiv : PointH (G) x.val 1 ≃+ K (X.residueField x.val) n :=
  let := dvr_closedPoint hd x
  (milnorPointInclusionEquiv I x.val hx (n + 1) 1).trans (pointResidueEquivCurve hd x n)

theorem relativeInteriorEquiv_curveRelativeDifferential (a : K X.functionField (n + 1)) :
    let := dvr_closedPoint hd x
    relativeInteriorEquiv hd I x hx n (curveRelativeDifferential hd hi (n + 1) a x) =
      stalkResidue x.val n a := by
  let := dvr_closedPoint hd x
  let b := (milnorGenericRelativeEquiv I hi (n + 1)).symm a
  change pointResidueEquivCurve hd x n
    (localSumMap (ι) 1 (curveDifferential hd (G) b) x) = _
  rw [curveDifferential_natural, curveDifferential_apply]
  exact (pointResidueEquivCurve_pointBoundary hd x n _).trans
    (congrArg (stalkResidue x.val n) ((milnorGenericRelativeEquiv I hi (n + 1)).apply_symm_apply a))

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
