/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.FieldSections
public import Nyll.SchemeTheory.Nisnevich.SupportSequence

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-! # Local vanishing on the Nisnevich site

A positive-degree class becomes zero over a Nisnevich neighbourhood of
any given field-valued point. Dimension shifting reduces the claim to
local surjectivity of an epimorphism of sheaves. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V W : X.Etale}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    {K : Type u} [Field K]

private theorem locally_zero_of_boundary
    {S : ShortComplex (Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})}
    (hS : S.ShortExact) (x : Spec (.of K) ⟶ U.left) (a : cohomology U S.X₃ 0) :
    ∃ (V : X.Etale) (g : V ⟶ U) (y : Spec (.of K) ⟶ V.left),
      y ≫ g.left = x ∧ res S.X₁ g 1 (a.comp hS.extClass rfl) = 0 := by
  have := hS.epi_g
  obtain ⟨V, g, y, t, hy, ht⟩ := exists_lift_at_fieldPoint S.g x
    (sections U S.X₃ (Ext.addEquiv₀ a))
  refine ⟨V, g, y, hy, ?_⟩
  let b := (sections V S.X₂).symm t
  have hb : (free X.smallNisnevichTopology).map g ≫ Ext.addEquiv₀ a = b ≫ S.g := by
    apply (sections V S.X₃).injective
    rw [sections_map, sections_comp, ← ht]
    exact (congrArg (S.g.hom.app (op V)) ((sections V S.X₂).apply_symm_apply t)).symm
  have he : res S.X₃ g 0 a = Ext.mk₀ (b ≫ S.g) := by
    rw [← hb, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]
    rfl
  change (Ext.mk₀ _).comp (a.comp hS.extClass rfl) (zero_add 1) = 0
  rw [← Ext.comp_assoc_of_second_deg_zero]
  change (res S.X₃ g 0 a).comp hS.extClass rfl = 0
  rw [he, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    hS.comp_extClass, Ext.comp_zero]

/-- Each positive-degree class vanishes locally at any field-valued point,
without extending the field. -/
theorem cohomology_locally_zero (x : Spec (.of K) ⟶ U.left) (n : ℕ)
    (a : cohomology U F (n + 1)) :
    ∃ (V : X.Etale) (g : V ⟶ U) (y : Spec (.of K) ⟶ V.left),
      y ≫ g.left = x ∧ res F g (n + 1) a = 0 := by
  induction n generalizing F with
  | zero =>
    let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
      (cokernel.condition (Injective.ι F))
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι F) }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ _ hS a (Ext.eq_zero_of_injective _) rfl
    rw [← hb]
    exact locally_zero_of_boundary hS x b
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
      (cokernel.condition (Injective.ι F))
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι F) }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ _ hS a (Ext.eq_zero_of_injective _) rfl
    obtain ⟨V, g, y, hy, hg⟩ := ih b
    refine ⟨V, g, y, hy, ?_⟩
    rw [← hb]
    simp only [res, pull, Ext.bilinearComp_apply_apply] at hg ⊢
    rw [← Ext.comp_assoc _ _ _ (zero_add (n + 1)) rfl (by rw [zero_add]), hg, Ext.zero_comp]

end AlgebraicGeometry.Scheme.Nisnevich
