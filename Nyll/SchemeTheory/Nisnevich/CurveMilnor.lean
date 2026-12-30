/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.CurveSource
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormal

/-! # The first cohomology of a Milnor sheaf on a normal curve

Under the generic and closed-point identifications, the coniveau
differential has components the tame residues in the discrete valuation
rings at closed points. Its values are in a direct sum, so this also
proves simultaneous finiteness of support for the residues. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open scoped DirectSum
open MilnorSupport RingMilnor

variable {X : Scheme.{u}} [IsIntegral X] (hd : height (genericPoint X) = 1)

local notation "η" => genericPoint X

variable [IsNoetherian X] [IsNormal X] {n : ℕ}

local notation "M" n:max => absolute (symbolsFunctor (n + 1)) X

/-- The closed summands in residue-field coordinates. -/
def curveDivisorEquiv (n : ℕ) :
    (⨁ x : closedPoints X, PointH (M n) x.val 1) ≃+
      ⨁ x : closedPoints X, K (X.residueField x.val) n :=
  DirectSum.congrAddEquiv fun x => by
    letI := dvr_closedPoint hd x
    exact pointResidueEquivCurve hd x n

theorem curveDivisorEquiv_apply (x : closedPoints X)
    (b : ⨁ x : closedPoints X, PointH (M n) x.val 1) :
    letI := dvr_closedPoint hd x
    curveDivisorEquiv hd n b x = pointResidueEquivCurve hd x n (b x) := rfl

/-- All tame residues of a Milnor class on the function field. -/
def curveResidues (n : ℕ) :
    K X.functionField (n + 1) →+ ⨁ x : closedPoints X, K (X.residueField x.val) n :=
  (curveDivisorEquiv hd n).toAddMonoidHom.comp
    ((curveDifferential hd (M n)).comp (milnorGenericEquiv X (n + 1)).symm.toAddMonoidHom)

theorem curveResidues_apply (x : closedPoints X) (a : K X.functionField (n + 1)) :
    letI := dvr_closedPoint hd x
    curveResidues hd n a x = stalkResidue x.val n a := by
  let := dvr_closedPoint hd x
  change curveDivisorEquiv hd n
    (curveDifferential hd (M n) ((milnorGenericEquiv X (n + 1)).symm a)) x = _
  rw [curveDifferential_apply, curveDivisorEquiv_apply]
  exact (pointResidueEquivCurve_pointBoundary hd x n _).trans
    (congrArg (stalkResidue x.val n) ((milnorGenericEquiv X (n + 1)).apply_symm_apply a))

theorem curveResidues_range (n : ℕ) :
    (curveDifferential hd (M n)).range.map (curveDivisorEquiv hd n).toAddMonoidHom =
      (curveResidues hd n).range := by
  rw [curveResidues, AddMonoidHom.range_comp, AddMonoidHom.range_comp,
    AddMonoidHom.range_eq_top_of_surjective (milnorGenericEquiv X (n + 1)).symm.toAddMonoidHom
      (milnorGenericEquiv X (n + 1)).symm.surjective, AddSubgroup.map_top]

/-- Cohomology in terms of residue-field classes modulo tame residues. -/
def curveMilnorCohomologyEquiv (n : ℕ) :
    Sheaf.H.{u + 1} (M n) 1 ≃+
      ((⨁ x : closedPoints X, K (X.residueField x.val) n) ⧸ (curveResidues hd n).range) :=
  (curveCohomologyEquiv hd (M n)).symm.trans
    (QuotientAddGroup.congr _ _ (curveDivisorEquiv hd n) (curveResidues_range hd n))

theorem curveMilnorCohomologyEquiv_localToGlobal
    (b : ⨁ x : closedPoints X, PointH (M n) x.val 1) :
    curveMilnorCohomologyEquiv hd n (localToGlobal (M n) 1 b) =
      QuotientAddGroup.mk (curveDivisorEquiv hd n b) := by
  rw [curveMilnorCohomologyEquiv, AddEquiv.trans_apply,
    curveCohomologyEquiv_symm_localToGlobal]
  rfl

theorem curveMilnorCohomologyEquiv_symm_mk
    (b : ⨁ x : closedPoints X, K (X.residueField x.val) n) :
    (curveMilnorCohomologyEquiv hd n).symm (QuotientAddGroup.mk b) =
      localToGlobal (M n) 1 ((curveDivisorEquiv hd n).symm b) := by
  apply (curveMilnorCohomologyEquiv hd n).injective
  rw [AddEquiv.apply_symm_apply, curveMilnorCohomologyEquiv_localToGlobal,
    AddEquiv.apply_symm_apply]

end AlgebraicGeometry.Scheme.Nisnevich
