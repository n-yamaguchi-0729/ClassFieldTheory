/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.FieldSections
public import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

/-! # Testing equality of Nisnevich sections at field-valued points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X : Scheme.{u}} {K L : Type u} [Field K] [Field L] {U V : X.Etale}
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

/-- Two sections agree near a field-valued point if they agree on a
Nisnevich neighbourhood equipped with a lift over the original field. -/
def AgreeAt (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (x : Spec (.of K) ⟶ U.left) (a b : F.obj.obj (op U)) : Prop :=
  ∃ (V : X.Etale) (f : V ⟶ U) (y : Spec (.of K) ⟶ V.left),
    y ≫ f.left = x ∧ F.obj.map f.op a = F.obj.map f.op b

namespace AgreeAt

variable {x : Spec (.of K) ⟶ U.left}
    {a b c d : F.obj.obj (op U)}

theorem of_eq (h : a = b) : AgreeAt F x a b :=
  ⟨U, 𝟙 U, x, Category.comp_id _, congrArg _ h⟩

theorem symm (h : AgreeAt F x a b) : AgreeAt F x b a := by
  obtain ⟨V, f, y, hy, h⟩ := h
  exact ⟨V, f, y, hy, h.symm⟩

theorem refine (h : AgreeAt F x a b) (f : V ⟶ U)
    (y : Spec (.of K) ⟶ V.left) (hy : y ≫ f.left = x) :
    AgreeAt F y (F.obj.map f.op a) (F.obj.map f.op b) := by
  obtain ⟨W, g, z, hz, h⟩ := h
  have hp : IsPullback (pullback.fst f g).left (pullback.snd f g).left f.left g.left :=
    (IsPullback.of_hasPullback f g).map (Scheme.Etale.forget X ⋙ Over.forget X)
  refine ⟨_, _, hp.lift y z (hy.trans hz.symm), hp.lift_fst _ _ _, ?_⟩
  have he := congrArg (F.obj.map (pullback.snd f g).op) h
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
    ← op_comp, pullback.condition, op_comp, F.obj.map_comp]
  exact he

theorem of_refinement (f : V ⟶ U) (y : Spec (.of K) ⟶ V.left) (hy : y ≫ f.left = x)
    (h : AgreeAt F y (F.obj.map f.op a) (F.obj.map f.op b)) : AgreeAt F x a b := by
  obtain ⟨W, g, z, hz, h⟩ := h
  refine ⟨W, g ≫ f, z, ?_, ?_⟩
  · change z ≫ g.left ≫ f.left = x
    rw [← Category.assoc, hz, hy]
  · rw [op_comp, F.obj.map_comp]
    exact h

theorem trans (h : AgreeAt F x a b) (h' : AgreeAt F x b c) : AgreeAt F x a c := by
  obtain ⟨V, f, y, hy, h⟩ := h
  exact of_refinement f y hy (h ▸ h'.refine f y hy)

theorem add (h : AgreeAt F x a b) (h' : AgreeAt F x c d) :
    AgreeAt F x (a + c) (b + d) := by
  obtain ⟨V, f, y, hy, h⟩ := h
  apply of_refinement f y hy
  rw [map_add, map_add, h]
  obtain ⟨W, g, z, hz, h'⟩ := h'.refine f y hy
  refine ⟨W, g, z, hz, ?_⟩
  rw [map_add, map_add, h']

theorem sub_eq_zero_iff : AgreeAt F x (a - b) 0 ↔ AgreeAt F x a b := by
  unfold AgreeAt
  simp only [map_sub, map_zero, sub_eq_zero]

theorem changeField (h : AgreeAt F x a b) (i : Spec (.of L) ⟶ Spec (.of K)) :
    AgreeAt F (i ≫ x) a b := by
  obtain ⟨V, f, y, hy, h⟩ := h
  exact ⟨V, f, i ≫ y, by rw [Category.assoc, hy], h⟩

theorem map (h : AgreeAt F x a b) (η : F ⟶ G) :
    AgreeAt G x (η.hom.app (op U) a) (η.hom.app (op U) b) := by
  obtain ⟨V, f, y, hy, h⟩ := h
  refine ⟨V, f, y, hy, ?_⟩
  rw [← NatTrans.naturality_apply η.hom, ← NatTrans.naturality_apply η.hom, h]

end AgreeAt

/-- The residue fields suffice to test equality, without extending them
to separable closures. -/
theorem sections_ext_at_residueFields {a b : F.obj.obj (op U)}
    (h : ∀ x : U.left, AgreeAt F (U.left.fromSpecResidueField x) a b) : a = b := by
  let R := Presheaf.equalizerSieve (F := F.obj) (X := op U) a b
  have hR : R ∈ X.smallNisnevichTopology U := by
    apply mem_smallNisnevichTopology_iff.mpr
    intro x
    obtain ⟨V, f, y, hy, he⟩ := h x
    exact ⟨V, f, he, y, hy⟩
  exact F.isSeparated U R hR a b (fun _ _ hf => hf)

end AlgebraicGeometry.Scheme.Nisnevich
