/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PointBoundary

/-! # The last boundary in the coniveau complex -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open scoped DirectSum

variable {X : Scheme.{u}} {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    {S T R : Finset (closedPoints X)} {x : closedPoints X} {n : ℕ} [NoetherianSpace X]

/-- Sum of the local boundary maps from one-dimensional points to
closed points. -/
def coniveauBoundary (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (n : ℕ) : (⨁ p : PointOne X, PointH F p.val n) →+ ClosedSum F (n + 1) := by
  classical
  exact DirectSum.toAddMonoid (β := fun p : PointOne X => PointH F p.val n)
    fun p => pointBoundary F p n

open Classical in
theorem coniveauBoundary_of (p : PointOne X) (a : PointH F p.val n) :
    coniveauBoundary F n (DirectSum.of (fun q : PointOne X => PointH F q.val n) p a) =
      pointBoundary F p n a :=
  DirectSum.toAddMonoid_of (fun q => pointBoundary F q n) p a

theorem closedToOpen_coniveauBoundary (d : ⨁ p : PointOne X, PointH F p.val n) :
    closedToOpen F (n + 1) (coniveauBoundary F n d) = 0 := by
  classical
  induction d using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of p a => rw [coniveauBoundary_of, closedToOpen_pointBoundary]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

theorem finiteBoundary_mem_range_of_closure (p : PointOne X)
    (a : RelH F (inf_le_left : punctured S ⊓ awayPoint p.val ≤ punctured S) n) :
    finiteBoundary F S n (relForget F inf_le_left n a) ∈ (coniveauBoundary F n).range := by
  classical
  let b : ClosureH F p.val (punctured S) n := a
  refine ⟨DirectSum.of _ p (puncturedClass F p S n b), ?_⟩
  rw [coniveauBoundary_of, pointBoundary_class]
  rfl

end AlgebraicGeometry.Scheme.Nisnevich
