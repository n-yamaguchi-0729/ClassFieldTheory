/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.ChowDegree

/-! # Nonempty proper schemes have classes of positive degree -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ChowZero

variable {k : Type u} [Field k] {X : Scheme.{u}} [Nonempty X]
    (p : X ⟶ Spec (.of k)) [IsProper p]

/-- A single closed point gives a class of strictly positive degree. This
does not require the existence of a rational point. -/
theorem exists_positive_degree : ∃ a : ChowZero p, 0 < degree p a := by
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X))
    isClosed_univ.isLocallyClosed
  let a : closedPoints X := ⟨x, hx⟩
  refine ⟨classOf p (ZeroCycle.point a), ?_⟩
  rw [degree_classOf, ZeroCycle.degree_point]
  exact Int.natCast_pos.mpr (p.residueDegree_pos_of_closed a)

end AlgebraicGeometry.ChowZero
