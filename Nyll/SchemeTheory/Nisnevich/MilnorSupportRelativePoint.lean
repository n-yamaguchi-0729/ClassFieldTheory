/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeExact
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeInterior

/-! # The Milnor point group at the modulus of a normal curve

In positive degrees the component of the coniveau boundary is the
canonical quotient of the Milnor group of the function field by the
image of integral symbols with one entry congruent to one.
-/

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

variable (hx : x.val ∈ I.support) {d : ℕ} (hn : 0 < d)

local notation "𝓖" => relative (symbolsFunctor d) I

/-- The point group along the modulus, expressed as a quotient of fractions. -/
def relativePointEquiv : PointH (𝓖) x.val 1 ≃+
    (K X.functionField d ⧸ fractionCongruence X.functionField (I.stalkIdeal x.val) d) :=
  (closedPointLocalEquiv (𝓖) x 1).symm.trans
    ((QuotientAddGroup.quotientKerEquivOfSurjective (relativeLocalDifferential hd I hi x d)
      (relativeLocalDifferential_surjective hd I hi x hx hn)).symm.trans
        (QuotientAddGroup.quotientAddEquivOfEq (relativeLocalDifferential_ker hd I hi x hx hn)))

theorem relativePointEquiv_closed (a : K X.functionField d) :
    relativePointEquiv hd I hi x hx hn
      (closedPointLocalEquiv (𝓖) x 1 (relativeLocalDifferential hd I hi x d a)) =
        QuotientAddGroup.mk a := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective (relativeLocalDifferential hd I hi x d)
    (relativeLocalDifferential_surjective hd I hi x hx hn)
  let f := QuotientAddGroup.quotientAddEquivOfEq (relativeLocalDifferential_ker hd I hi x hx hn)
  exact (congrArg (e.symm.trans f)
    ((closedPointLocalEquiv (𝓖) x 1).symm_apply_apply _)).trans
      (congrArg f (e.symm_apply_apply (QuotientAddGroup.mk a)))

/-- The boundary at the point really is the quotient map, including its sign. -/
theorem relativePointEquiv_curveRelativeDifferential (a : K X.functionField d) :
    relativePointEquiv hd I hi x hx hn (curveRelativeDifferential hd hi d a x) =
      QuotientAddGroup.mk a := by
  rw [curveRelativeDifferential_apply]
  exact relativePointEquiv_closed hd I hi x hx hn a

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
