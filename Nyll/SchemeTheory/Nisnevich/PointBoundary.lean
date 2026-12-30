/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PuncturedPoint
public import Nyll.SchemeTheory.Nisnevich.FiniteBoundary

/-! # The boundary from a one-dimensional point

Forget the point-closure support on a punctured neighbourhood and take
the localization boundary at the punctures. Compatibility and the
vanishing criterion for local classes show that the result depends
only on the class at the point. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    {S T R : Finset (closedPoints X)} {x : closedPoints X} {n : ℕ} {p : PointOne X}

/-- Boundary evaluated on a punctured representative. -/
def puncturedBoundary (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (p : PointOne X) (S : Finset (closedPoints X)) (n : ℕ) :
    ClosureH F p.val (punctured S) n →+ ClosedSum F (n + 1) :=
  (finiteBoundary F S n).comp (closureForget F p.val (punctured S) n)

theorem puncturedBoundary_res (p : PointOne X) (h : S ⊆ T)
    (a : ClosureH F p.val (punctured S) n) :
    puncturedBoundary F p T n (closureRes F p.val (punctured_antitone h) n a) =
      puncturedBoundary F p S n a := by
  rw [puncturedBoundary, AddMonoidHom.comp_apply, closureForget_res, finiteBoundary_res h]
  rfl

variable [NoetherianSpace X]

private theorem puncturedBoundary_zero (p : PointOne X) (a : ClosureH F p.val (punctured S) n)
    (h : puncturedClass F p S n a = 0) : puncturedBoundary F p S n a = 0 := by
  obtain ⟨T, i, he⟩ := (puncturedClass_eq_zero_iff p a).mp h
  rw [← puncturedBoundary_res p i a, he, map_zero]

theorem puncturedBoundary_congr (p : PointOne X) (a : ClosureH F p.val (punctured S) n)
    (b : ClosureH F p.val (punctured T) n)
    (he : puncturedClass F p S n a = puncturedClass F p T n b) :
    puncturedBoundary F p S n a = puncturedBoundary F p T n b := by
  classical
  have h : S ⊆ S ∪ T := Finset.subset_union_left
  have k : T ⊆ S ∪ T := Finset.subset_union_right
  have hz := puncturedBoundary_zero p
    (closureRes F p.val (punctured_antitone h) n a -
      closureRes F p.val (punctured_antitone k) n b) (by
        rw [map_sub, puncturedClass_res h, puncturedClass_res k, he, sub_self])
  rw [map_sub, puncturedBoundary_res p h, puncturedBoundary_res p k] at hz
  exact sub_eq_zero.mp hz

/-- Evaluation of the boundary on any chosen representative of the local class. -/
def boundaryValue (p : PointOne X) (c : PointH F p.val n) : ClosedSum F (n + 1) :=
  puncturedBoundary F p (exists_puncturedClass p c).choose n
    (exists_puncturedClass p c).choose_spec.choose

private theorem boundaryValue_class (p : PointOne X) (a : ClosureH F p.val (punctured S) n) :
    boundaryValue p (puncturedClass F p S n a) = puncturedBoundary F p S n a :=
  puncturedBoundary_congr p _ a
    (exists_puncturedClass p (puncturedClass F p S n a)).choose_spec.choose_spec

private theorem exists_common_puncturedClass (p : PointOne X) (c d : PointH F p.val n) :
    ∃ (S : Finset (closedPoints X)) (a b : ClosureH F p.val (punctured S) n),
      puncturedClass F p S n a = c ∧ puncturedClass F p S n b = d := by
  classical
  obtain ⟨S, a, rfl⟩ := exists_puncturedClass p c
  obtain ⟨T, b, rfl⟩ := exists_puncturedClass p d
  refine ⟨S ∪ T, _, _, puncturedClass_res Finset.subset_union_left a,
    puncturedClass_res Finset.subset_union_right b⟩

/-- The coniveau differential from the local class at one point of
dimension one to the direct sum over all closed points. -/
def pointBoundary (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (p : PointOne X) (n : ℕ) : PointH F p.val n →+ ClosedSum F (n + 1) where
  toFun := boundaryValue p
  map_zero' := by
    have h := boundaryValue_class p (F := F) (n := n) (S := ∅) 0
    rw [map_zero, map_zero] at h
    exact h
  map_add' c d := by
    obtain ⟨S, a, b, rfl, rfl⟩ := exists_common_puncturedClass p c d
    rw [← map_add, boundaryValue_class, boundaryValue_class, boundaryValue_class, map_add]

theorem pointBoundary_class (p : PointOne X) (a : ClosureH F p.val (punctured S) n) :
    pointBoundary F p n (puncturedClass F p S n a) =
      finiteBoundary F S n (closureForget F p.val (punctured S) n a) :=
  boundaryValue_class p a

theorem closedToOpen_pointBoundary (p : PointOne X) (c : PointH F p.val n) :
    closedToOpen F (n + 1) (pointBoundary F p n c) = 0 := by
  obtain ⟨S, a, rfl⟩ := exists_puncturedClass p c
  rw [pointBoundary_class, closedToOpen_finiteBoundary]

end AlgebraicGeometry.Scheme.Nisnevich
