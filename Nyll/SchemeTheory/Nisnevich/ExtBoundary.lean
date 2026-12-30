/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! # The connecting morphism for cohomology with supports

Contravariant exactness of Ext, with the degree shift written as `n + 1`
and explicit naturality for diagrams of short exact sequences. -/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

namespace CategoryTheory.Sheaf.Support

variable {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]
    {A B C : D}

/-- Restriction in the first argument of Ext. -/
abbrev pull (f : A ⟶ B) (F : D) (n : ℕ) : Ext B F n →+ Ext A F n :=
  (Ext.mk₀ f).precomp F (zero_add n)

variable {F : D} {n : ℕ}

theorem pull_comp (f : A ⟶ B) (g : B ⟶ C) (x : Ext C F n) :
    pull f F n (pull g F n x) = pull (f ≫ g) F n x :=
  Ext.mk₀_comp_mk₀_assoc f g x

theorem pull_id (x : Ext A F n) : pull (𝟙 A) F n x = x := Ext.mk₀_id_comp x

theorem pull_zero (x : Ext B F n) : pull (0 : A ⟶ B) F n x = 0 := by
  simp only [pull, Ext.bilinearComp_apply_apply, Ext.mk₀_zero, Ext.zero_comp]

theorem pull_add (f g : A ⟶ B) (x : Ext B F n) :
    pull (f + g) F n x = pull f F n x + pull g F n x := by
  simp only [pull, Ext.bilinearComp_apply_apply, Ext.mk₀_add, Ext.add_comp]

theorem pull_bijective (f : A ⟶ B) [IsIso f] (F : D) (n : ℕ) :
    Function.Bijective (pull f F n) := by
  refine ⟨Function.LeftInverse.injective (g := pull (inv f) F n) ?_,
    Function.RightInverse.surjective (g := pull (inv f) F n) ?_⟩
  · intro x
    rw [pull_comp, IsIso.inv_hom_id, pull_id]
  · intro x
    rw [pull_comp, IsIso.hom_inv_id, pull_id]

variable {S T : ShortComplex D}

/-- The boundary map given by Yoneda product with the extension class. -/
abbrev boundary (hS : S.ShortExact) (F : D) (n : ℕ) :
    Ext S.X₁ F n →+ Ext S.X₃ F (n + 1) :=
  hS.extClass.precomp F (Nat.add_comm 1 n)

theorem boundary_natural (hS : S.ShortExact) (hT : T.ShortExact)
    (f : S ⟶ T) (x : Ext T.X₁ F n) :
    boundary hS F n (pull f.τ₁ F n x) = pull f.τ₃ F (n + 1) (boundary hT F n x) := by
  simp only [pull, boundary, Ext.bilinearComp_apply_apply]
  rw [← Ext.comp_assoc_of_second_deg_zero, hS.extClass_naturality hT f,
    Ext.comp_assoc _ _ _ _ (Nat.add_comm 1 n) (by rw [zero_add, Nat.add_comm])]

theorem boundary_eq_zero_iff (hS : S.ShortExact) (x : Ext S.X₁ F n) :
    boundary hS F n x = 0 ↔ ∃ y, pull S.f F n y = x := by
  refine ⟨Ext.contravariant_sequence_exact₁ hS F x (Nat.add_comm 1 n), ?_⟩
  rintro ⟨y, rfl⟩
  exact hS.extClass_comp_assoc y (h := Nat.add_comm 1 n)

theorem pull_eq_zero_iff (hS : S.ShortExact) (x : Ext S.X₂ F n) :
    pull S.f F n x = 0 ↔ ∃ y, pull S.g F n y = x := by
  refine ⟨Ext.contravariant_sequence_exact₂ hS F x, ?_⟩
  rintro ⟨y, rfl⟩
  rw [pull_comp, S.zero, pull_zero]

theorem pull_succ_eq_zero_iff (hS : S.ShortExact) (x : Ext S.X₃ F (n + 1)) :
    pull S.g F (n + 1) x = 0 ↔ ∃ y, boundary hS F n y = x := by
  refine ⟨fun h => Ext.contravariant_sequence_exact₃ hS F x h (Nat.add_comm 1 n), ?_⟩
  rintro ⟨y, rfl⟩
  exact hS.comp_extClass_assoc y (Nat.add_comm 1 n)

end CategoryTheory.Sheaf.Support
