/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.CurveSource
public import Nyll.SchemeTheory.Nisnevich.MilnorGenericRelative
public import Nyll.SchemeTheory.Nisnevich.ConiveauCoefficients

/-! # Generic-to-closed Milnor presentation with a modulus on a curve

The group of relations is the image of the function-field Milnor
group. Its local components are the connecting maps for coefficients
with modulus, including at points in the support. Relaxation leaves
the source unchanged. -/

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

variable {I J : X.IdealSheafData} (hi : genericPoint X ∉ I.support)
    (hj : genericPoint X ∉ J.support)

local notation "M" d:max => relative (symbolsFunctor d) I
local notation "L" d:max => relative (symbolsFunctor d) J

section

variable [NoetherianSpace X]

theorem curveDifferential_natural {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (t : F ⟶ G) (a : PointH F (η) 0) :
    localSumMap t 1 (curveDifferential hd F a) =
      curveDifferential hd G (pointMap t (η) 0 a) := by
  rw [curveDifferential_apply, curveDifferential_apply, closedSumLocalEquiv_natural]
  exact congrArg (closedSumLocalEquiv G 1) (closedSumMap_pointBoundary t (genericOne hd) a)

/-- Relation of a function-field Milnor class, with its local modulus conditions. -/
def curveRelativeDifferential (hd : height (genericPoint X) = 1)
    (hi : genericPoint X ∉ I.support) (d : ℕ) :
    K X.functionField d →+ ⨁ x : closedPoints X, PointH (M d) x.val 1 :=
  (curveDifferential hd (M d)).comp (milnorGenericRelativeEquiv I hi d).symm.toAddMonoidHom

theorem curveRelativeDifferential_apply {d : ℕ} (a : K X.functionField d) :
    curveRelativeDifferential hd hi d a =
      closedSumLocalEquiv (M d) 1
        (pointBoundary (M d) (genericOne hd) 0 ((milnorGenericRelativeEquiv I hi d).symm a)) :=
  curveDifferential_apply hd (M d) ((milnorGenericRelativeEquiv I hi d).symm a)

theorem curveRelativeDifferential_range (d : ℕ) :
    (curveRelativeDifferential hd hi d).range = (curveDifferential hd (M d)).range := by
  rw [curveRelativeDifferential, AddMonoidHom.range_comp,
    AddMonoidHom.range_eq_top_of_surjective (milnorGenericRelativeEquiv I hi d).symm.toAddMonoidHom
      (milnorGenericRelativeEquiv I hi d).symm.surjective,
    AddSubgroup.map_top]

theorem curveRelativeDifferential_relax (i : I ≤ J) {d : ℕ} (a : K X.functionField d) :
    localSumMap (relax (symbolsFunctor d) i) 1 (curveRelativeDifferential hd hi d a) =
      curveRelativeDifferential hd hj d a := by
  change localSumMap (relax (symbolsFunctor d) i) 1 (curveDifferential hd (M d)
    ((milnorGenericRelativeEquiv I hi d).symm a)) = _
  rw [curveDifferential_natural, pointMap_relax_milnorGenericRelativeEquiv_symm i hi hj]
  rfl

end

variable [IsNoetherian X]

/-- First Nisnevich cohomology with modulus as a quotient by function-field classes. -/
def curveRelativeCohomologyEquiv (d : ℕ) :
    ((⨁ x : closedPoints X, PointH (M d) x.val 1) ⧸
      (curveRelativeDifferential hd hi d).range) ≃+ Sheaf.H.{u + 1} (M d) 1 :=
  (QuotientAddGroup.quotientAddEquivOfEq (curveRelativeDifferential_range hd hi d)).trans
    (curveCohomologyEquiv hd (M d))

theorem curveRelativeCohomologyEquiv_mk {d : ℕ}
    (a : ⨁ x : closedPoints X, PointH (M d) x.val 1) :
    curveRelativeCohomologyEquiv hd hi d (QuotientAddGroup.mk a) =
      localToGlobal (M d) 1 a := rfl

theorem curveRelativeCohomologyEquiv_symm_localToGlobal {d : ℕ}
    (a : ⨁ x : closedPoints X, PointH (M d) x.val 1) :
    (curveRelativeCohomologyEquiv hd hi d).symm (localToGlobal (M d) 1 a) =
      QuotientAddGroup.mk a :=
  (curveRelativeCohomologyEquiv hd hi d).symm_apply_apply (QuotientAddGroup.mk a)

/-- Relax the modulus on the local presentation. -/
def curveRelativeMap (i : I ≤ J) (d : ℕ) :
    ((⨁ x : closedPoints X, PointH (M d) x.val 1) ⧸ (curveRelativeDifferential hd hi d).range) →+
      ((⨁ x : closedPoints X, PointH (L d) x.val 1) ⧸ (curveRelativeDifferential hd hj d).range) :=
  QuotientAddGroup.map _ _ (localSumMap (relax (symbolsFunctor d) i) 1) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨a, (curveRelativeDifferential_relax hd hi hj i a).symm⟩)

theorem curveRelativeCohomologyEquiv_relax (i : I ≤ J) {d : ℕ}
    (a : (⨁ x : closedPoints X, PointH (M d) x.val 1) ⧸
      (curveRelativeDifferential hd hi d).range) :
    Sheaf.H.map (relax (symbolsFunctor d) i) 1 (curveRelativeCohomologyEquiv hd hi d a) =
      curveRelativeCohomologyEquiv hd hj d (curveRelativeMap hd hi hj i d a) := by
  induction a using QuotientAddGroup.induction_on with
  | _ b => exact localToGlobal_natural _ b

theorem curveRelativeCohomologyEquiv_symm_relax (i : I ≤ J) {d : ℕ}
    (a : Sheaf.H.{u + 1} (M d) 1) :
    curveRelativeMap hd hi hj i d ((curveRelativeCohomologyEquiv hd hi d).symm a) =
      (curveRelativeCohomologyEquiv hd hj d).symm
        (Sheaf.H.map (relax (symbolsFunctor d) i) 1 a) := by
  apply (curveRelativeCohomologyEquiv hd hj d).eq_symm_apply.mpr
  rw [← curveRelativeCohomologyEquiv_relax, AddEquiv.apply_symm_apply]

end AlgebraicGeometry.Scheme.Nisnevich
