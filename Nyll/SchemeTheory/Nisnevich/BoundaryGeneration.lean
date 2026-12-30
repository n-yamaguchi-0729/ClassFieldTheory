/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.BoundarySplitting

/-! # Generation of the relations by one-dimensional points

Remove finitely many extra closed points so that a selected curve
closure is disjoint from the remaining support. This leaves a
relation supported on one fewer component. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    {S T R : Finset (closedPoints X)} {x : closedPoints X} {n : ℕ}

theorem finiteBoundary_mem_range_of_support [NoetherianSpace X]
    (E : Finset X) (hd : ∀ x ∈ E, height x ≤ 1) (a : OpenH F (punctured S) n)
    (ha : openRes F (inf_le_left : punctured S ⊓ awaySet E ≤ punctured S) n a = 0) :
    finiteBoundary F S n a ∈ (coniveauBoundary F n).range := by
  classical
  induction E using Finset.induction_on generalizing S with
  | empty =>
    have h : punctured S ≤ punctured S ⊓ awaySet (∅ : Finset X) := by
      rw [awaySet_empty, inf_top_eq]
    have hz := openRes_zero_of_le le_rfl _ h a ha
    rw [openRes_id] at hz
    rw [hz, map_zero]
    exact AddSubgroup.zero_mem _
  | @insert x E hx ih =>
    have he : ∀ y ∈ E, height y ≤ 1 := fun y hy => hd y (Finset.mem_insert_of_mem hy)
    have hdim := hd x (Finset.mem_insert_self x E)
    by_cases hzero : height x = 0
    · let p : closedPoints X := ⟨x, isClosed_of_height_zero hzero⟩
      let T := insert p S
      have h : S ⊆ T := Finset.subset_insert _ _
      have hl : punctured T ⊓ awaySet E ≤ awaySet (insert x E) := by
        rw [awaySet_insert]
        have hp : punctured T ≤ awayPoint x := by
          rw [show T = insert p S from rfl, punctured_insert, punctured_singleton]
          exact inf_le_left
        exact inf_le_inf_right _ hp
      rw [← finiteBoundary_res h a]
      exact ih he _ (openRes_zero_after_puncturing h hl a ha)
    let p : PointOne X := ⟨x, le_antisymm hdim (Order.one_le_iff_ne_zero.mpr hzero)⟩
    obtain ⟨R, hr⟩ := exists_punctured_disjoint hx hdim he
    let T := S ∪ R
    have h : S ⊆ T := Finset.subset_union_left
    have k : R ⊆ T := Finset.subset_union_right
    have hl : punctured T ≤ awayPoint p.val ⊔ awaySet E :=
      (punctured_antitone k).trans hr.le
    rw [awaySet_insert] at ha
    rw [← finiteBoundary_res h a]
    exact finiteBoundary_mem_of_disjoint p hl _
      (openRes_zero_after_puncturing h inf_le_right a ha) (fun b => ih he b)

/-- The final two terms of the coniveau complex present top-degree
cohomology. This is the exactness in Kerz, *Ideles in higher dimension*,
equation (15), before specializing the coefficients. -/
theorem coniveau_exact [IsNoetherian X]
    (hd : topologicalKrullDim X ≤ ((n + 1 : ℕ) : WithBot ℕ∞))
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) :
    (closedToOpen F (n + 1)).ker = (coniveauBoundary F n).range := by
  apply AddSubgroup.ext
  intro d
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro he
    obtain ⟨S, a, rfl⟩ := (closedToOpen_eq_zero_iff d).mp he
    obtain ⟨E, hd', ha⟩ := exists_curve_support hd S a
    exact finiteBoundary_mem_range_of_support E hd' a ha
  · rintro ⟨c, rfl⟩
    exact closedToOpen_coniveauBoundary c

end AlgebraicGeometry.Scheme.Nisnevich
