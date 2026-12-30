/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportExact
public import Nyll.SchemeTheory.Nisnevich.ClosedPointLocal

/-! # The Milnor coniveau differential of a normal integral curve

The group at a closed point is the Milnor K-group of the residue field
in one lower degree. Under this identification the actual component of
the coniveau boundary is the tame residue with uniformizer first.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}}

open RingMilnor Order

variable [IsIntegral X] [NoetherianSpace X] (hd : height (genericPoint X) = 1)
    (x : closedPoints X)

variable [IsLocallyNoetherian X] [IsNormal X]
    [IsDiscreteValuationRing (X.presheaf.stalk x.val)] (n : ℕ)

local notation "𝓕" => absolute (symbolsFunctor (n + 1)) X

/-- Identify the closed summand via the two quotients of rational Milnor classes. -/
def closedResidueEquivCurve : ClosedPointH (𝓕) x 1 ≃+ K (X.residueField x.val) n :=
  (QuotientAddGroup.quotientKerEquivOfSurjective (localDifferential hd x n)
    (localDifferential_surjective hd x n)).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq (localDifferential_ker hd x n)).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective (stalkResidue x.val n)
          (stalkResidue_surjective x.val n)))

theorem closedResidueEquivCurve_localDifferential (a : K X.functionField (n + 1)) :
    closedResidueEquivCurve hd x n (localDifferential hd x n a) = stalkResidue x.val n a := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective (localDifferential hd x n)
    (localDifferential_surjective hd x n)
  let f := (QuotientAddGroup.quotientAddEquivOfEq (localDifferential_ker hd x n)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (stalkResidue x.val n)
      (stalkResidue_surjective x.val n))
  exact congrArg f (e.symm_apply_apply (QuotientAddGroup.mk a))

/-- The local cohomology group defined as a limit over neighbourhoods. -/
def pointResidueEquivCurve : PointH (𝓕) x.val 1 ≃+ K (X.residueField x.val) n :=
  (closedPointLocalEquiv (𝓕) x 1).symm.trans (closedResidueEquivCurve hd x n)

theorem pointResidueEquivCurve_closed (a : ClosedPointH (𝓕) x 1) :
    pointResidueEquivCurve hd x n (closedPointLocalEquiv (𝓕) x 1 a) =
      closedResidueEquivCurve hd x n a :=
  congrArg (closedResidueEquivCurve hd x n) ((closedPointLocalEquiv (𝓕) x 1).symm_apply_apply a)

theorem closedResidueEquivCurve_pointBoundary (a : PointH (𝓕) (genericPoint X) 0) :
    closedResidueEquivCurve hd x n
        (projection (𝓕) x 1 (pointBoundary (𝓕) (genericOne hd) 0 a)) =
      stalkResidue x.val n (milnorGenericEquiv X (n + 1) a) := by
  obtain ⟨b, rfl⟩ := (milnorGenericEquiv X (n + 1)).symm.surjective a
  rw [AddEquiv.apply_symm_apply]
  exact closedResidueEquivCurve_localDifferential hd x n b

theorem pointResidueEquivCurve_pointBoundary (a : PointH (𝓕) (genericPoint X) 0) :
    pointResidueEquivCurve hd x n
        (closedPointLocalEquiv (𝓕) x 1
          (projection (𝓕) x 1 (pointBoundary (𝓕) (genericOne hd) 0 a))) =
      stalkResidue x.val n (milnorGenericEquiv X (n + 1) a) :=
  (pointResidueEquivCurve_closed hd x n _).trans (closedResidueEquivCurve_pointBoundary hd x n a)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
