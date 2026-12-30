/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SupportLift
public import Mathlib.Algebra.DirectSum.Basic

/-! # The direct sum over closed points

This is the union of the groups with finite closed support. Its map
to ordinary cohomology forgets the support of each summand. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open scoped DirectSum

variable {X : Scheme.{u}} {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    {S T R : Finset (closedPoints X)} {x : closedPoints X} {n : ℕ}

section

variable (F)

/-- The closed-point term of the coniveau complex. -/
def ClosedSum (n : ℕ) : Type (u + 1) := ⨁ x : closedPoints X, ClosedPointH F x n

instance closedSum_addCommGroup (n : ℕ) : AddCommGroup (ClosedSum F n) :=
  inferInstanceAs (AddCommGroup (⨁ x : closedPoints X, ClosedPointH F x n))

/-- Include a point in the closed-point direct sum. -/
def pointIn (x : closedPoints X) (n : ℕ) : ClosedPointH F x n →+ ClosedSum F n := by
  classical
  exact DirectSum.of (fun y => ClosedPointH F y n) x

/-- Turn a class supported on a finite set into its point components. -/
def fromFinite (S : Finset (closedPoints X)) (n : ℕ) : FiniteSupportH F S n →+ ClosedSum F n :=
  finiteSupportLift S fun y => pointIn F y n

/-- Forgetting the support on each component. -/
def closedToOpen (n : ℕ) : ClosedSum F n →+ OpenH F ⊤ n := by
  classical
  exact DirectSum.toAddMonoid (β := fun x => ClosedPointH F x n) fun y => forgetFinite F {y} n

end

theorem fromFinite_pointSupport (h : x ∈ S) (a : ClosedPointH F x n) :
    fromFinite F S n (pointSupport F h n a) = pointIn F x n a :=
  finiteSupportLift_point _ h a

theorem fromFinite_enlarge (h : S ⊆ T) (a : FiniteSupportH F S n) :
    fromFinite F T n (enlargeSupport F h n a) = fromFinite F S n a :=
  finiteSupportLift_enlarge _ h a

theorem closedToOpen_pointIn (a : ClosedPointH F x n) :
    closedToOpen F n (pointIn F x n a) = forgetFinite F {x} n a := by
  classical
  exact DirectSum.toAddMonoid_of (β := fun y => ClosedPointH F y n)
    (fun y => forgetFinite F {y} n) x a

theorem closedToOpen_fromFinite (a : FiniteSupportH F S n) :
    closedToOpen F n (fromFinite F S n a) = forgetFinite F S n a := by
  have h : (closedToOpen F n).comp (fromFinite F S n) = forgetFinite F S n := by
    apply finiteSupport_ext
    intro y hy b
    rw [AddMonoidHom.comp_apply, fromFinite_pointSupport, closedToOpen_pointIn]
    exact (forgetFinite_enlarge (Finset.singleton_subset_iff.mpr hy) b).symm
  exact DFunLike.congr_fun h a

/-- Every direct-sum element is represented by a class with finite support. -/
theorem exists_fromFinite (d : ClosedSum F n) :
    ∃ (S : Finset (closedPoints X)) (a : FiniteSupportH F S n), fromFinite F S n a = d := by
  classical
  change (⨁ x : closedPoints X, ClosedPointH F x n) at d
  induction d using DirectSum.induction_on with
  | zero => exact ⟨∅, 0, map_zero _⟩
  | of y a =>
    exact ⟨{y}, pointSupport F (Finset.mem_singleton_self y) n a,
      fromFinite_pointSupport _ a⟩
  | add u v hu hv =>
    obtain ⟨S, a, rfl⟩ := hu
    obtain ⟨T, b, rfl⟩ := hv
    refine ⟨S ∪ T, enlargeSupport F Finset.subset_union_left n a +
      enlargeSupport F Finset.subset_union_right n b, ?_⟩
    rw [map_add, fromFinite_enlarge, fromFinite_enlarge]
    rfl

end AlgebraicGeometry.Scheme.Nisnevich
