/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauInclusion

/-! # Sum of the local cohomology groups in a codimension stratum -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {P Q T : Pair x r}

open DirectSum

/-- Sum supported classes on the points of a codimension stratum. -/
def sumPoints (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (x : X) (r n : ℕ) :
    (⨁ p : Stratum x r, PointH F p.val n) →+ Layer F x r n := by
  classical
  exact DirectSum.toAddMonoid (β := fun p : Stratum x r => PointH F p.val n)
    (fun p => includePoint p F n)

open Classical in
theorem sumPoints_of (p : Stratum x r) (c : PointH F p.val n) :
    sumPoints F x r n (DirectSum.of (fun q : Stratum x r => PointH F q.val n) p c) =
      includePoint p F n c :=
  DirectSum.toAddMonoid_of (fun q => includePoint q F n) p c

variable [NoetherianSpace X]

theorem component_sumPoints (p : Stratum x r) (d : ⨁ q : Stratum x r, PointH F q.val n) :
    component p F n (sumPoints F x r n d) = d p := by
  classical
  induction d using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, DFinsupp.zero_apply]
  | of q a =>
    rw [sumPoints_of]
    by_cases h : p = q
    · subst q
      rw [component_includePoint, DirectSum.of_eq_same]
    · rw [component_includePoint_other q h, DirectSum.of_eq_of_ne _ _ _ h]
  | add a b ha hb => rw [map_add, map_add, ha, hb, DFinsupp.add_apply]

theorem sumPoints_injective (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (n : ℕ) : Function.Injective (sumPoints F x r n) := by
  intro a b e
  apply DFinsupp.ext
  intro p
  rw [← component_sumPoints p a, ← component_sumPoints p b, e]

omit [NoetherianSpace X] in
theorem singleClass_mem_range (p : Stratum x r) (h : Below x (r + 1) U)
    (a : ClosureH F p.val U n) :
    singleClass p h F n a ∈ (sumPoints F x r n).range := by
  classical
  exact ⟨DirectSum.of (fun q : Stratum x r => PointH F q.val n) p
    (pointClass F p.val (p.mem h) n a), (sumPoints_of p _).trans
    (includePoint_class p h a)⟩

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
