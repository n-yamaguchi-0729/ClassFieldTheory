/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.FieldGerms

/-! # Local equality and restriction on the small Nisnevich site -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X : Scheme.{u}} {K L : Type u} [Field K] [Field L] {U V : X.Etale}
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

variable {a b : F.obj.obj (op U)}

/-- Agreement at a scheme point, using its own residue field. -/
abbrev AgreeAtPoint (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (x : U.left) (a b : F.obj.obj (op U)) :=
  AgreeAt F (U.left.fromSpecResidueField x) a b

theorem agreeAtPoint_pullback (f : V ⟶ U) (y : V.left)
    (h : AgreeAtPoint F (f.left y) a b) :
    AgreeAtPoint F y (F.obj.map f.op a) (F.obj.map f.op b) := by
  have h' := h.changeField (Spec.map (f.left.residueFieldMap y))
  exact h'.refine f _ (f.left.SpecMap_residueFieldMap_fromSpecResidueField y).symm

/-- It suffices to check agreement on the set-theoretic image in order
to prove equality after restriction. The residue fields above the image
may be larger than the fields at the points of the image. -/
theorem map_eq_of_agreeAtPoint (f : V ⟶ U)
    (h : ∀ y : V.left, AgreeAtPoint F (f.left y) a b) :
    F.obj.map f.op a = F.obj.map f.op b :=
  sections_ext_at_residueFields fun y => agreeAtPoint_pullback f y (h y)

theorem map_eq_zero_of_agreeAtPoint (f : V ⟶ U)
    (h : ∀ y : V.left, AgreeAtPoint F (f.left y) a 0) :
    F.obj.map f.op a = 0 :=
  (map_eq_of_agreeAtPoint f h).trans (map_zero _)

/-- A field point in the image of an open immersion lifts through it
with its field unchanged. -/
theorem exists_open_lift_at_point (f : V ⟶ U) [IsOpenImmersion f.left]
    (x : U.left) (hx : x ∈ Set.range f.left) :
    ∃ y : Spec (U.left.residueField x) ⟶ V.left,
      y ≫ f.left = U.left.fromSpecResidueField x := by
  have h : Set.range (U.left.fromSpecResidueField x) ⊆ Set.range f.left := by
    rw [Scheme.range_fromSpecResidueField]
    exact Set.singleton_subset_iff.mpr hx
  exact ⟨IsOpenImmersion.lift f.left _ h, IsOpenImmersion.lift_fac _ _ _⟩

/-- Equality on an open neighbourhood implies Nisnevich agreement. -/
theorem agreeAtPoint_of_map_eq (f : V ⟶ U) [IsOpenImmersion f.left]
    {x : U.left} (hx : x ∈ Set.range f.left) (h : F.obj.map f.op a = F.obj.map f.op b) :
    AgreeAtPoint F x a b := by
  obtain ⟨y, hy⟩ := exists_open_lift_at_point f x hx
  exact ⟨V, f, y, hy, h⟩

end AlgebraicGeometry.Scheme.Nisnevich
