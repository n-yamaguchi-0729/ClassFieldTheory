/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureDifferential
public import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle

/-! # Curves on a surface with closed points of codimension two

The dimension-one points coincide with the codimension-one points.
In particular every branch through a closed point comes from a curve,
and only finitely many curves miss a dense open. -/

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

variable [IsIntegral X] [NoetherianSpace X] {z : closedPoints X}
    (hd : ∀ w : closedPoints X, coheight w.val = 2)

omit [IsIntegral X] in
theorem exists_closed_specialization (x : X) : ∃ w : closedPoints X, x ⤳ w.val := by
  obtain ⟨y, h, hy⟩ := isClosed_closure.exists_closed_singleton
    (Set.singleton_nonempty x).closure
  exact ⟨⟨y, mem_closedPoints_iff.mpr hy⟩, specializes_iff_mem_closure.mpr h⟩

include hd in
theorem coheight_of_curve (p : PointOne X) : coheight p.val = 1 := by
  obtain ⟨w, h⟩ := exists_closed_specialization p.val
  exact coheight_of_incident (hd w) p h

omit [IsIntegral X] in
include hd in
theorem closed_of_coheight_ge_two (h : 2 ≤ coheight x) : IsClosed ({x} : Set X) := by
  obtain ⟨w, hw⟩ := exists_closed_specialization x
  by_cases e : x ⤳ w.val ∧ w.val ⤳ x
  · rw [(e.1.antisymm e.2).eq]
    exact mem_closedPoints_iff.mp w.property
  have hl : w.val < x := ⟨hw, fun g => e ⟨hw, g⟩⟩
  have hn := (add_le_add_left h 1).trans (coheight_add_one_le hl)
  rw [hd w] at hn
  exact False.elim ((by decide : ¬ ((2 : ℕ∞) + 1 ≤ 2)) hn)

omit [IsIntegral X] in
include hd in
theorem height_of_branch (q : Branch z.val) : height q.val = 1 := by
  have hl : z.val < q.val := by
    refine ⟨q.property.1, fun e => ?_⟩
    have h := congrArg coheight (q.property.1.antisymm e).eq
    rw [hd z, q.property.2] at h
    exact (by decide : (1 : ℕ∞) ≠ 2) h
  refine le_antisymm ?_ (le_add_self.trans (height_add_one_le hl))
  apply (height_le_coe_iff (n := 1)).mpr
  intro y hy
  have h := coheight_add_one_le hy
  rw [q.property.2] at h
  rw [height_of_isClosed (closed_of_coheight_ge_two hd h), Nat.cast_one]
  exact zero_lt_one

/-- The dimension-one point under a branch through a closed point. -/
def curveOfBranch (q : Branch z.val) : PointOne X := ⟨q.val, height_of_branch hd q⟩

include hd in
theorem finite_curves_outside (h : genericPoint X ∈ U) :
    {p : PointOne X | p.val ∉ U}.Finite := by
  have : Nonempty U := ⟨⟨_, h⟩⟩
  exact ((Stacks.Chow.finite_notMem_coheight_eq_one U).preimage
    (f := fun p : PointOne X => p.val) Subtype.val_injective.injOn).subset
      (fun p hp => ⟨hp, coheight_of_curve hd p⟩)

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
