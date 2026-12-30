/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.BoundaryGeneration
public import Nyll.SchemeTheory.Nisnevich.ClosedPointLocal
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The top cohomology group as a coniveau cokernel

For an abelian Nisnevich sheaf on a Noetherian scheme of dimension
at most `n + 1`, the local groups in degrees `n` at one-dimensional
points and `n+1` at closed points present the global group in degree
`n+1`. Both local terms are defined using all open neighbourhoods.

This is equation (15) of Kerz, *Ideles in higher dimension*,
arXiv:0907.5337v3. The proof uses localization, excision, and the
dimension filtration by supports directly. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open scoped DirectSum

variable {X : Scheme.{u}} {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    {S T R : Finset (closedPoints X)} {x : closedPoints X} {n : ℕ}

/-- The forgetful map from the local terms at closed points. -/
def localToGlobal (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    (⨁ x : closedPoints X, PointH F x.val n) →+ Sheaf.H.{u + 1} F n :=
  (openTopEquiv F n).toAddMonoidHom.comp
    ((closedToOpen F n).comp (closedSumLocalEquiv F n).symm.toAddMonoidHom)

theorem localToGlobal_apply (a : ⨁ x : closedPoints X, PointH F x.val n) :
    localToGlobal F n a =
      openTopEquiv F n (closedToOpen F n ((closedSumLocalEquiv F n).symm a)) := rfl

open Classical in
theorem localToGlobal_of (x : closedPoints X) (a : PointH F x.val n) :
    localToGlobal F n (DirectSum.of (fun y : closedPoints X => PointH F y.val n) x a) =
      openTopEquiv F n (forgetFinite F {x} n ((closedPointLocalEquiv F x n).symm a)) := by
  have he : (closedSumLocalEquiv F n).symm
      (DirectSum.of (fun y : closedPoints X => PointH F y.val n) x a) =
        pointIn F x n ((closedPointLocalEquiv F x n).symm a) :=
    DirectSum.map_of (fun y : closedPoints X =>
      (closedPointLocalEquiv F y n).symm.toAddMonoidHom) x a
  rw [localToGlobal_apply, he, closedToOpen_pointIn]

theorem localToGlobal_surjective [IsNoetherian X] (hd : topologicalKrullDim X ≤ n)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) :
    Function.Surjective (localToGlobal F n) :=
  (openTopEquiv F n).surjective.comp
    ((closedToOpen_surjective hd F).comp (closedSumLocalEquiv F n).symm.surjective)

/-- The last coniveau differential in local-group coordinates. -/
def coniveauDifferential [NoetherianSpace X]
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    (⨁ p : PointOne X, PointH F p.val n) →+ ⨁ x : closedPoints X, PointH F x.val (n + 1) :=
  (closedSumLocalEquiv F (n + 1)).toAddMonoidHom.comp (coniveauBoundary F n)

open Classical in
theorem coniveauDifferential_of [NoetherianSpace X] (p : PointOne X) (a : PointH F p.val n) :
    coniveauDifferential F n (DirectSum.of (fun q : PointOne X => PointH F q.val n) p a) =
      closedSumLocalEquiv F (n + 1) (pointBoundary F p n a) :=
  congrArg (closedSumLocalEquiv F (n + 1)) (coniveauBoundary_of p a)

variable [IsNoetherian X]
    (hd : topologicalKrullDim X ≤ ((n + 1 : ℕ) : WithBot ℕ∞))
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})

include hd in
theorem localToGlobal_ker :
    (localToGlobal F (n + 1)).ker = (coniveauDifferential F n).range := by
  apply AddSubgroup.ext
  intro a
  rw [AddMonoidHom.mem_ker, localToGlobal_apply, AddEquiv.map_eq_zero_iff,
    ← AddMonoidHom.mem_ker, coniveau_exact hd]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, (closedSumLocalEquiv F (n + 1)).eq_symm_apply.mp hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, (closedSumLocalEquiv F (n + 1)).eq_symm_apply.mpr hc⟩

include hd in
/-- Top Nisnevich cohomology as the cokernel of the point boundary. -/
def coniveauEquiv :
    ((⨁ x : closedPoints X, PointH F x.val (n + 1)) ⧸ (coniveauDifferential F n).range) ≃+
      Sheaf.H.{u + 1} F (n + 1) :=
  (QuotientAddGroup.quotientAddEquivOfEq (localToGlobal_ker hd F).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (localToGlobal_surjective hd F))

theorem coniveauEquiv_mk (a : ⨁ x : closedPoints X, PointH F x.val (n + 1)) :
    coniveauEquiv hd F (QuotientAddGroup.mk a) = localToGlobal F (n + 1) a := rfl

theorem coniveauEquiv_symm_localToGlobal
    (a : ⨁ x : closedPoints X, PointH F x.val (n + 1)) :
    (coniveauEquiv hd F).symm (localToGlobal F (n + 1) a) = QuotientAddGroup.mk a :=
  (coniveauEquiv hd F).symm_apply_apply (QuotientAddGroup.mk a)

end AlgebraicGeometry.Scheme.Nisnevich
