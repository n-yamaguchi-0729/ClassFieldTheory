/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureInclusion

/-! # The direct sum of the branches of a local surface

Each individual inclusion is split by taking its own component and
killed by taking any other component. In particular their sum is injective. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

variable [IsIntegral X] {P Q T : Pair x}

open scoped DirectSum

variable [NoetherianSpace X] (hd : coheight x = 2)

/-- Sum supported classes on branches of the punctured local scheme. -/
def branchSum (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    (⨁ p : Branch x, PointH F p.val n) →+ PairGerm F x n := by
  classical
  exact DirectSum.toAddMonoid (β := fun p : Branch x => PointH F p.val n)
    (fun p => includeBranch hd p F n)

open Classical in
theorem branchSum_of (p : Branch x) (c : PointH F p.val n) :
    branchSum hd F n (DirectSum.of (fun q : Branch x => PointH F q.val n) p c) =
      includeBranch hd p F n c :=
  DirectSum.toAddMonoid_of (fun q => includeBranch hd q F n) p c

theorem component_branchSum (p : Branch x) (d : ⨁ q : Branch x, PointH F q.val n) :
    component p hd F n (branchSum hd F n d) = d p := by
  classical
  induction d using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, DFinsupp.zero_apply]
  | of q a =>
    rw [branchSum_of]
    by_cases h : p = q
    · subst q
      rw [component_includeBranch, DirectSum.of_eq_same]
    · rw [component_includeBranch_other hd q h, DirectSum.of_eq_of_ne _ _ _ h]
  | add a b ha hb => rw [map_add, map_add, ha, hb, DFinsupp.add_apply]

theorem branchSum_injective (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (n : ℕ) : Function.Injective (branchSum hd F n) := by
  intro a b e
  apply DFinsupp.ext
  intro p
  rw [← component_branchSum hd p a, ← component_branchSum hd p b, e]

theorem singleClass_mem_range (p : Branch x) (h : x ∈ U)
    (a : ClosureH F p.val (U ⊓ awayPoint x) n) :
    singleClass hd p h F n a ∈ (branchSum hd F n).range := by
  classical
  exact ⟨DirectSum.of (fun q : Branch x => PointH F q.val n) p
    (pointClass F p.val (p.mem hd h) n a), (branchSum_of hd p _).trans
    (includeBranch_class hd p h a)⟩

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
