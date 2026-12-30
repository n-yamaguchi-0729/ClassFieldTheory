/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.FieldSections
public import Nyll.SchemeTheory.Nisnevich.SupportSequence
public import Mathlib.CategoryTheory.Sites.LocallyInjective

/-! # Degree-zero cohomology and evaluation at Nisnevich-local objects

A covering sieve on the spectrum of a field contains the identity.
Consequently sheafification does not change the sections there. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V : X.Etale} {K : Type u} [Field K]
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

/-- Degree-zero cohomology of any test object is its group of sections. -/
def cohomologyZeroEquiv (U : X.Etale)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) :
    cohomology U F 0 ≃+ F.obj.obj (op U) :=
  Ext.addEquiv₀.trans (sections U F)

theorem cohomologyZeroEquiv_res (g : V ⟶ U) (a : cohomology U F 0) :
    cohomologyZeroEquiv V F (res F g 0 a) = F.obj.map g.op (cohomologyZeroEquiv U F a) := by
  have e : Ext.addEquiv₀ (res F g 0 a) =
      (free X.smallNisnevichTopology).map g ≫ Ext.addEquiv₀ a := by
    apply (Ext.mk₀_bijective _ _).injective
    rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]
    rfl
  exact (congrArg (sections V F) e).trans (sections_map g _)

theorem id_mem_of_split {R : Sieve U} {g : V ⟶ U} (hg : R g)
    (i : U.left ⟶ V.left) (h : i ≫ g.left = 𝟙 _) : R (𝟙 U) := by
  let j : U ⟶ V := MorphismProperty.Over.homMk i (by
    rw [← MorphismProperty.Over.w g, ← Category.assoc, h, Category.id_comp])
  have hj : j ≫ g = 𝟙 U := MorphismProperty.Over.Hom.ext h
  rw [← hj]
  exact R.downward_closed hg j

theorem id_mem_of_field (e : Spec (.of K) ≅ U.left)
    (R : Sieve U) (hR : R ∈ X.smallNisnevichTopology U) : R (𝟙 U) := by
  obtain ⟨V, g, hg, y, hy⟩ := hR e.hom
  exact id_mem_of_split hg (e.inv ≫ y) (by rw [Category.assoc, hy, e.inv_hom_id])

theorem toSheafify_bijective_of_split
    (h : ∀ R : Sieve U, R ∈ X.smallNisnevichTopology U → R (𝟙 U))
    (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    Function.Bijective ((toSheafify X.smallNisnevichTopology P).app (op U)) := by
  let J := X.smallNisnevichTopology
  let f := toSheafify J P
  constructor
  · intro a b hab
    have he : P.map (𝟙 U).op a = P.map (𝟙 U).op b :=
      h _ (Presheaf.equalizerSieve_mem J f a b hab)
    rwa [op_id, P.map_id, ConcreteCategory.id_apply, ConcreteCategory.id_apply] at he
  · intro a
    obtain ⟨b, hb⟩ := h _ (Presheaf.imageSieve_mem J f a)
    rw [op_id, (sheafify J P).map_id, ConcreteCategory.id_apply] at hb
    exact ⟨b, hb⟩

theorem toSheafify_bijective_of_field (e : Spec (.of K) ≅ U.left)
    (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    Function.Bijective ((toSheafify X.smallNisnevichTopology P).app (op U)) :=
  toSheafify_bijective_of_split (id_mem_of_field e) P

end AlgebraicGeometry.Scheme.Nisnevich
