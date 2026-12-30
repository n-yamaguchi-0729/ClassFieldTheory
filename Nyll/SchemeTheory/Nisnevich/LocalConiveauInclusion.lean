/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSingle

/-! # Including local cohomology as a summand of a stratum -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {P Q T : Pair x r}

variable (p : Stratum x r)

theorem singleClass_congr (h : Below x (r + 1) U) (k : Below x (r + 1) V)
    (a : ClosureH F p.val U n) (b : ClosureH F p.val V n)
    (e : pointClass F p.val (p.mem h) n a = pointClass F p.val (p.mem k) n b) :
    singleClass p h F n a = singleClass p k F n b := by
  have hw : Below x (r + 1) (U ⊓ V) := h.inf k
  rw [← singleClass_res p hw inf_le_left, ← singleClass_res p hw inf_le_right]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply singleClass_eq_zero
  rw [map_sub, pointClass_res, pointClass_res, e, sub_self]

/-- Push one local class to the germ of supported cohomology. -/
def singleValue (c : PointH F p.val n) : Layer F x r n :=
  let e := exists_singleClass p c
  singleClass p e.choose_spec.choose F n e.choose_spec.choose_spec.choose

theorem singleValue_class (h : Below x (r + 1) U) (a : ClosureH F p.val U n) :
    singleValue p (pointClass F p.val (p.mem h) n a) = singleClass p h F n a :=
  let e := exists_singleClass p (pointClass F p.val (p.mem h) n a)
  singleClass_congr p e.choose_spec.choose h e.choose_spec.choose_spec.choose a
    e.choose_spec.choose_spec.choose_spec

/-- The inclusion of the summand corresponding to one point. -/
def includePoint (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    PointH F p.val n →+ Layer F x r n where
  toFun := singleValue p
  map_zero' := by
    have hx : Below x (r + 1) ⊤ := Below.top _ _
    have e := singleValue_class (F := F) (n := n) p hx 0
    rw [map_zero, map_zero] at e
    exact e
  map_add' c d := by
    obtain ⟨U, h, a, rfl⟩ := exists_singleClass p c
    obtain ⟨V, k, b, rfl⟩ := exists_singleClass p d
    have hw : Below x (r + 1) (U ⊓ V) := h.inf k
    rw [← pointClass_res (p.mem hw) (inf_le_left : U ⊓ V ≤ U),
      ← pointClass_res (p.mem hw) (inf_le_right : U ⊓ V ≤ V),
      ← map_add, singleValue_class p hw, singleValue_class p hw,
      singleValue_class p hw, map_add]

theorem includePoint_class (h : Below x (r + 1) U) (a : ClosureH F p.val U n) :
    includePoint p F n (pointClass F p.val (p.mem h) n a) = singleClass p h F n a :=
  singleValue_class p h a

variable [NoetherianSpace X]

theorem component_includePoint (c : PointH F p.val n) :
    component p F n (includePoint p F n c) = c := by
  obtain ⟨U, h, a, rfl⟩ := exists_singleClass p c
  rw [includePoint_class p h, component_singleClass]

theorem component_includePoint_other {q : Stratum x r} (e : q ≠ p) (c : PointH F p.val n) :
    component q F n (includePoint p F n c) = 0 := by
  obtain ⟨U, h, a, rfl⟩ := exists_singleClass p c
  rw [includePoint_class p h, component_singleClass_other p e]

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
