/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureCurveApproximation

/-! # Eliminating the boundary curves from the coniveau presentation

One rational symbol removes the entire boundary part of a relation
between point classes. One may simultaneously avoid any prescribed
finite family of interior curves. The corrected tuple gives the same
relation by the vanishing of the consecutive coniveau differentials. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open scoped DirectSum
open MilnorSupport

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] {z : closedPoints X}
    (hd : ∀ w : closedPoints X, coheight w.val = 2)

local notation "η" => genericPoint X

open RingMilnor

variable (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

local notation "N" d:max => relative (symbolsFunctor d) I

include hd hi in
omit [IsNormal X] in
theorem finite_boundary_curves : {p : PointOne X | p.val ∈ I.support}.Finite :=
  (finite_curves_outside hd (U := I.support.compl) hi).subset (fun _ h ha => ha h)

variable [X.IsSeparated]

theorem exists_sub_genericMilnorDiagonal {S : Set (PointOne X)} (hS : S.Finite)
    (b : ⨁ p : PointOne X, PointH (N(n + 1)) p.val 1) :
    ∃ a : K X.functionField (n + 1),
      ∀ p, p.val ∈ I.support ∨ p ∈ S → (b - genericMilnorDiagonal hd I hi (n + 1) a) p = 0 := by
  obtain ⟨a, ha⟩ := exists_generic_prescribed hd I hi
    ((finite_boundary_curves hd I hi).union hS) (fun p => b p)
  refine ⟨a, fun p hp => ?_⟩
  rw [DFinsupp.sub_apply, ha p hp, sub_self]

include hd hi in
theorem exists_same_differential_avoiding {S : Set (PointOne X)} (hS : S.Finite)
    (b : ⨁ p : PointOne X, PointH (N(n + 1)) p.val 1) :
    ∃ c : ⨁ p : PointOne X, PointH (N(n + 1)) p.val 1,
      (∀ p, p.val ∈ I.support ∨ p ∈ S → c p = 0) ∧
      coniveauDifferential (N(n + 1)) 1 c = coniveauDifferential (N(n + 1)) 1 b := by
  obtain ⟨a, ha⟩ := exists_sub_genericMilnorDiagonal hd I hi hS b
  refine ⟨_, ha, ?_⟩
  rw [map_sub, coniveauDifferential_genericMilnorDiagonal, sub_zero]

include hd hi in
theorem exists_interior_curves (b : ⨁ p : PointOne X, PointH (N(n + 1)) p.val 1) :
    ∃ c : ⨁ p : PointOne X, PointH (N(n + 1)) p.val 1,
      (∀ p, p.val ∈ I.support → c p = 0) ∧
      coniveauDifferential (N(n + 1)) 1 c = coniveauDifferential (N(n + 1)) 1 b := by
  obtain ⟨c, hc, e⟩ := exists_same_differential_avoiding hd I hi Set.finite_empty b
  exact ⟨c, fun p h => hc p (Or.inl h), e⟩

include hd hi in
theorem mem_range_coniveauDifferential_iff (a : ⨁ z : closedPoints X, PointH (N(n + 1)) z.val 2) :
    a ∈ (coniveauDifferential (N(n + 1)) 1).range ↔
      ∃ c : ⨁ p : PointOne X, PointH (N(n + 1)) p.val 1,
        (∀ p, p.val ∈ I.support → c p = 0) ∧ coniveauDifferential (N(n + 1)) 1 c = a := by
  constructor
  · rintro ⟨b, rfl⟩
    exact exists_interior_curves hd I hi b
  · rintro ⟨c, _, hc⟩
    exact ⟨c, hc⟩

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
