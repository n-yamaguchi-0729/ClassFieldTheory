/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.PolynomialGaloisGroup

/-!
# Restriction of an action to a splitting field

An action whose only separable invariants are ground-field elements
induces the full Galois group on every finite Galois subextension.
This applies to a splitting field even when the ambient field is
transcendental over the base.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial IntermediateField

variable {F E G : Type*} [Field F] [Field E] [Algebra F E] [Group G]

/-- An action with no nontrivial separable invariants induces every
automorphism of a finite Galois subextension. -/
theorem surjective_restrictNormalHom_comp_of_fixed (L : Type*) [Field L] [Algebra F L]
    [Algebra L E] [IsScalarTower F L E] [FiniteDimensional F L] [IsGalois F L]
    (ρ : G →* Gal(E/F))
    (hρ : ∀ b : E, IsSeparable F b → (∀ g, ρ g b = b) → b ∈ Set.range (algebraMap F E)) :
    Function.Surjective ((AlgEquiv.restrictNormalHom L).comp ρ) := by
  let ψ := (AlgEquiv.restrictNormalHom L).comp ρ
  have hf : fixedField ψ.range = ⊥ := by
    refine eq_bot_iff.mpr fun z hz ↦ ?_
    let i := IsScalarTower.toAlgHom F L E
    have hsep := (Algebra.IsSeparable.isSeparable F z).map i i.injective
    have hfix (g : G) : ρ g (i z) = i z := by
      have he : ψ g z = z := (mem_fixedField_iff _ _).mp hz (ψ g) ⟨g, rfl⟩
      exact ((ρ g).restrictNormal_commutes L z).symm.trans (congrArg i he)
    obtain ⟨a, ha⟩ := hρ (i z) hsep hfix
    exact mem_bot.mpr ⟨a, i.injective ((i.commutes _).trans ha)⟩
  apply MonoidHom.range_eq_top.mp
  change ψ.range = ⊤
  rw [← fixingSubgroup_fixedField ψ.range, hf, fixingSubgroup_bot]

/-- On a separable polynomial's roots, the permutations induced by the
ambient action include every element of the polynomial Galois group. -/
theorem surjective_gal_restrict_comp_of_fixed {p : F[X]} (hp : p.Separable)
    [Fact (p.map (algebraMap F E)).Splits] (ρ : G →* Gal(E/F))
    (hρ : ∀ b : E, IsSeparable F b → (∀ g, ρ g b = b) → b ∈ Set.range (algebraMap F E)) :
    Function.Surjective ((Polynomial.Gal.restrict p E).comp ρ) := by
  have : IsGalois F p.SplittingField := IsGalois.of_separable_splitting_field hp
  exact surjective_restrictNormalHom_comp_of_fixed p.SplittingField ρ hρ

end HilbertianFields
