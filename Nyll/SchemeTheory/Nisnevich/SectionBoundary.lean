/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Connecting homomorphisms on sections

The section description of the connecting map is convenient on sites with a
terminal object. It gives a quotient presentation of the first cohomology
of a kernel whenever the middle sheaf has vanishing first cohomology. -/

@[expose] public section

noncomputable section

universe w' w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Sheaf.H

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
  {T : C} (hT : IsTerminal T)
  {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : S.ShortExact)

/-- The connecting map on sections over a terminal object. -/
def sectionBoundary : S.X₃.obj.obj (op T) →+ H.{w'} S.X₁ 1 :=
  (δ hS 0 1 rfl).comp (equiv₀ S.X₃ hT).symm.toAddMonoidHom

theorem sectionBoundary_eq_zero_iff (y : S.X₃.obj.obj (op T)) :
    sectionBoundary hT hS y = 0 ↔ ∃ x, S.g.hom.app (op T) x = y := by
  constructor
  · exact longSequence_equiv₀_exact₃ hS hT y
  · rintro ⟨x, rfl⟩
    change δ hS 0 1 rfl ((equiv₀ S.X₃ hT).symm (S.g.hom.app _ x)) = 0
    rw [← equiv₀_symm_naturality hT S.g x]
    have hz : AddCommGrpCat.ofHom (map S.g 0) ≫ AddCommGrpCat.ofHom (δ hS 0 1 rfl) = 0 :=
      (longSequence_exact hS 0 1 rfl).zero 1
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hz) ((equiv₀ S.X₂ hT).symm x)

theorem sectionBoundary_surjective (h : ∀ a : H.{w'} S.X₂ 1, a = 0) :
    Function.Surjective (sectionBoundary hT hS) := by
  intro x
  obtain ⟨z, hz⟩ := longSequence_exact₁ hS x (h _) rfl
  refine ⟨equiv₀ S.X₃ hT z, ?_⟩
  change δ hS 0 1 rfl ((equiv₀ S.X₃ hT).symm (equiv₀ S.X₃ hT z)) = x
  rw [AddEquiv.symm_apply_apply, hz]

theorem sectionBoundary_naturality
    {S' : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS' : S'.ShortExact)
    (f : S ⟶ S') (y : S.X₃.obj.obj (op T)) :
    sectionBoundary hT hS' (f.τ₃.hom.app (op T) y) = map f.τ₁ 1 (sectionBoundary hT hS y) := by
  change δ hS' 0 1 rfl ((equiv₀ S'.X₃ hT).symm (f.τ₃.hom.app _ y)) = _
  rw [← equiv₀_symm_naturality hT f.τ₃ y, δ_naturality 0 1 rfl hS hS' f]
  rfl

/-- First cohomology as the quotient of sections by liftable sections. -/
def sectionQuotientEquiv (h : ∀ a : H.{w'} S.X₂ 1, a = 0) :
    (S.X₃.obj.obj (op T) ⧸ (S.g.hom.app (op T)).hom.range) ≃+ H.{w'} S.X₁ 1 :=
  (QuotientAddGroup.quotientAddEquivOfEq (show (S.g.hom.app (op T)).hom.range =
      (sectionBoundary hT hS).ker from AddSubgroup.ext fun y =>
        (sectionBoundary_eq_zero_iff hT hS y).symm)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (sectionBoundary_surjective hT hS h))

theorem sectionQuotientEquiv_mk (h : ∀ a : H.{w'} S.X₂ 1, a = 0)
    (y : S.X₃.obj.obj (op T)) :
    sectionQuotientEquiv hT hS h (QuotientAddGroup.mk y) = sectionBoundary hT hS y := rfl

end CategoryTheory.Sheaf.H
