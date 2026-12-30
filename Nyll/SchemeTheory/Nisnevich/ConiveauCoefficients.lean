/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.ClosedCoefficients
public import Nyll.SchemeTheory.Nisnevich.Coniveau

/-! # Naturality of the top coniveau presentation

The differential commutes with change of coefficients already on
local groups, before passing to the cokernel. This gives compatibility
of the global presentation in both directions. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open scoped DirectSum

variable {X : Scheme.{u}}
    {F G L : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} (t : F ⟶ G) {n : ℕ}

theorem localToGlobal_natural (a : ⨁ x : closedPoints X, PointH F x.val n) :
    Sheaf.H.map t n (localToGlobal F n a) = localToGlobal G n (localSumMap t n a) := by
  rw [localToGlobal_apply, localToGlobal_apply, openTopEquiv_natural, closedToOpen_natural,
    closedSumLocalEquiv_symm_natural]

/-- Change coefficients in the local terms at one-dimensional points. -/
def curveSumMap (n : ℕ) :
    (⨁ p : PointOne X, PointH F p.val n) →+ ⨁ p : PointOne X, PointH G p.val n :=
  DirectSum.map fun p : PointOne X => pointMap t p.val n

open Classical in
theorem curveSumMap_of (p : PointOne X) (a : PointH F p.val n) :
    curveSumMap t n (DirectSum.of (fun q : PointOne X => PointH F q.val n) p a) =
      DirectSum.of (fun q : PointOne X => PointH G q.val n) p (pointMap t p.val n a) :=
  DirectSum.map_of (fun q : PointOne X => pointMap t q.val n) p a

section

variable [NoetherianSpace X]

theorem closedSumMap_pointBoundary (p : PointOne X) (c : PointH F p.val n) :
    closedSumMap t (n + 1) (pointBoundary F p n c) =
      pointBoundary G p n (pointMap t p.val n c) := by
  obtain ⟨S, a, rfl⟩ := exists_puncturedClass p c
  have e : pointMap t p.val n (puncturedClass F p S n a) =
      puncturedClass G p S n (closureMap t p.val (punctured S) n a) :=
    pointMap_class t (p.mem_punctured S) a
  rw [e, pointBoundary_class, pointBoundary_class, closedSumMap_finiteBoundary, closureMap_forget]

theorem coniveauDifferential_natural (a : ⨁ p : PointOne X, PointH F p.val n) :
    localSumMap t (n + 1) (coniveauDifferential F n a) =
      coniveauDifferential G n (curveSumMap t n a) := by
  classical
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | of p c =>
    rw [curveSumMap_of, coniveauDifferential_of, coniveauDifferential_of,
      closedSumLocalEquiv_natural, closedSumMap_pointBoundary]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- The map on coniveau cokernels induced by a morphism of sheaves. -/
def coniveauMap (n : ℕ) :
    ((⨁ x : closedPoints X, PointH F x.val (n + 1)) ⧸ (coniveauDifferential F n).range) →+
      ((⨁ x : closedPoints X, PointH G x.val (n + 1)) ⧸ (coniveauDifferential G n).range) :=
  QuotientAddGroup.map _ _ (localSumMap t (n + 1)) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨curveSumMap t n a, (coniveauDifferential_natural t a).symm⟩)

theorem coniveauMap_mk (a : ⨁ x : closedPoints X, PointH F x.val (n + 1)) :
    coniveauMap t n (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (localSumMap t (n + 1) a) := rfl

end

variable [IsNoetherian X] (hd : topologicalKrullDim X ≤ ((n + 1 : ℕ) : WithBot ℕ∞))

theorem coniveauEquiv_natural
    (a : (⨁ x : closedPoints X, PointH F x.val (n + 1)) ⧸ (coniveauDifferential F n).range) :
    Sheaf.H.map t (n + 1) (coniveauEquiv hd F a) =
      coniveauEquiv hd G (coniveauMap t n a) := by
  induction a using QuotientAddGroup.induction_on with
  | _ b => exact localToGlobal_natural t b

theorem coniveauEquiv_symm_natural (a : Sheaf.H.{u + 1} F (n + 1)) :
    coniveauMap t n ((coniveauEquiv hd F).symm a) =
      (coniveauEquiv hd G).symm (Sheaf.H.map t (n + 1) a) := by
  apply (coniveauEquiv hd G).eq_symm_apply.mpr
  rw [← coniveauEquiv_natural, AddEquiv.apply_symm_apply]

end AlgebraicGeometry.Scheme.Nisnevich
