/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureSingle

/-! # The map from local cohomology of a branch

One can push a class supported at a codimension-one point to the
punctured germ at a codimension-two specialization. -/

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

variable [NoetherianSpace X] (hd : coheight x = 2) (p : Branch x)

theorem singleClass_congr (h : x ∈ U) (k : x ∈ V)
    (a : ClosureH F p.val (U ⊓ awayPoint x) n) (b : ClosureH F p.val (V ⊓ awayPoint x) n)
    (e : pointClass F p.val (p.mem hd h) n a = pointClass F p.val (p.mem hd k) n b) :
    singleClass hd p h F n a = singleClass hd p k F n b := by
  have hw : x ∈ U ⊓ V := ⟨h, k⟩
  rw [← singleClass_res hd p hw inf_le_left, ← singleClass_res hd p hw inf_le_right]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply singleClass_eq_zero
  rw [map_sub, pointClass_res, pointClass_res, e, sub_self]

/-- Push one local class to the germ of supported cohomology. -/
def singleValue (c : PointH F p.val n) : PairGerm F x n :=
  let e := exists_singleClass hd p c
  singleClass hd p e.choose_spec.choose F n e.choose_spec.choose_spec.choose

theorem singleValue_class (h : x ∈ U) (a : ClosureH F p.val (U ⊓ awayPoint x) n) :
    singleValue hd p (pointClass F p.val (p.mem hd h) n a) = singleClass hd p h F n a :=
  let e := exists_singleClass hd p (pointClass F p.val (p.mem hd h) n a)
  singleClass_congr hd p e.choose_spec.choose h e.choose_spec.choose_spec.choose a
    e.choose_spec.choose_spec.choose_spec

/-- The inclusion of the summand corresponding to one branch. -/
def includeBranch (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    PointH F p.val n →+ PairGerm F x n where
  toFun := singleValue hd p
  map_zero' := by
    have hx : x ∈ (⊤ : X.Opens) := trivial
    have e := singleValue_class (F := F) (n := n) hd p hx 0
    rw [map_zero, map_zero] at e
    exact e
  map_add' c d := by
    obtain ⟨U, h, a, rfl⟩ := exists_singleClass hd p c
    obtain ⟨V, k, b, rfl⟩ := exists_singleClass hd p d
    have hw : x ∈ U ⊓ V := ⟨h, k⟩
    rw [← pointClass_res (p.mem hd hw) (inf_le_inf_right _ (inf_le_left : U ⊓ V ≤ U)),
      ← pointClass_res (p.mem hd hw) (inf_le_inf_right _ (inf_le_right : U ⊓ V ≤ V)),
      ← map_add, singleValue_class hd p hw, singleValue_class hd p hw,
      singleValue_class hd p hw, map_add]

theorem includeBranch_class (h : x ∈ U) (a : ClosureH F p.val (U ⊓ awayPoint x) n) :
    includeBranch hd p F n (pointClass F p.val (p.mem hd h) n a) = singleClass hd p h F n a :=
  singleValue_class hd p h a

theorem component_includeBranch (c : PointH F p.val n) :
    component p hd F n (includeBranch hd p F n c) = c := by
  obtain ⟨U, h, a, rfl⟩ := exists_singleClass hd p c
  rw [includeBranch_class hd p h, component_singleClass]

theorem component_includeBranch_other {q : Branch x} (e : q ≠ p) (c : PointH F p.val n) :
    component q hd F n (includeBranch hd p F n c) = 0 := by
  obtain ⟨U, h, a, rfl⟩ := exists_singleClass hd p c
  rw [includeBranch_class hd p h, component_singleClass_other hd p e]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
