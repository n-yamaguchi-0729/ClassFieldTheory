/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.Definitions.LocalClassFieldTheory.FiniteAbelianLocalExtension
public import Nyll.ClassFieldTheory.Theorems.LocalClassFieldTheory.FiniteAbelianLocalReciprocityUnramifiedHomExt
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UniverseFrobenius
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Valuation.Extension
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteUnramified

/-!
# Uniqueness of normalized families on unramified members

Two finite local reciprocity families with the norm kernels and arithmetic
Frobenius residue normalization agree on every unramified valued member. This
does not assert uniqueness on ramified members of the families.
-/

@[expose] public section

open LocalFieldTheory (localNormSubgroup)

open scoped ValuativeRel

noncomputable section

universe u

namespace ClassFieldTheory

/-- The norm-kernel and arithmetic Frobenius conditions determine the value of
two local reciprocity families at an unramified member. -/
theorem finiteAbelianLocalReciprocity_unramified_family_ext
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (f g : (E : FiniteAbelianLocalExtension K) →
      Kˣ →ₜ* (E.val ≃ₐ[K] E.val))
    (hfker : ∀ E : FiniteAbelianLocalExtension K,
      (f E).toMonoidHom.ker = E.normSubgroup)
    (hgker : ∀ E : FiniteAbelianLocalExtension K,
      (g E).toMonoidHom.ker = E.normSubgroup)
    (hfrob : ∀ (E : FiniteAbelianLocalExtension K)
      [ValuativeRel E.val] [UniformSpace E.val] [IsUniformAddGroup E.val]
      [IsNonarchimedeanLocalField E.val]
      [Valuation.HasExtension (ValuativeRel.valuation K)
        (ValuativeRel.valuation E.val)],
      (𝓂[E.val] : Ideal 𝒪[E.val]).ramificationIdx 𝒪[K] = 1 →
      ∀ (π : 𝒪[K])
        (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K))
        (x : 𝒪[E.val]),
        ∃ z : 𝒪[E.val],
          (z : E.val) =
            (f E ((Units.mk0 (π : K) hπ.ne_zero)⁻¹)) (x : E.val) ∧
          IsLocalRing.residue 𝒪[E.val] z =
            (IsLocalRing.residue 𝒪[E.val] x) ^ Nat.card 𝓀[K])
    (hgrob : ∀ (E : FiniteAbelianLocalExtension K)
      [ValuativeRel E.val] [UniformSpace E.val] [IsUniformAddGroup E.val]
      [IsNonarchimedeanLocalField E.val]
      [Valuation.HasExtension (ValuativeRel.valuation K)
        (ValuativeRel.valuation E.val)],
      (𝓂[E.val] : Ideal 𝒪[E.val]).ramificationIdx 𝒪[K] = 1 →
      ∀ (π : 𝒪[K])
        (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K))
        (x : 𝒪[E.val]),
        ∃ z : 𝒪[E.val],
          (z : E.val) =
            (g E ((Units.mk0 (π : K) hπ.ne_zero)⁻¹)) (x : E.val) ∧
          IsLocalRing.residue 𝒪[E.val] z =
            (IsLocalRing.residue 𝒪[E.val] x) ^ Nat.card 𝓀[K])
    (E : FiniteAbelianLocalExtension K)
    [ValuativeRel E.val] [UniformSpace E.val] [IsUniformAddGroup E.val]
    [IsNonarchimedeanLocalField E.val]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation E.val)]
    (hUnram : (𝓂[E.val] : Ideal 𝒪[E.val]).ramificationIdx 𝒪[K] = 1)
    (π : 𝒪[K])
    (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K)) :
    f E = g E := by
  let : LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
      K E.val := ⟨hUnram⟩
  have hfϖ :
      f E ((Units.mk0 (π : K) hπ.ne_zero)⁻¹) =
        LocalClassFieldTheory.abelianLocalArtinMap K E.val
          ((Units.mk0 (π : K) hπ.ne_zero)⁻¹) :=
    (LocalClassFieldTheory.Universe.abelianLocalArtinMap_inverseUniformizer_residue_pow_iff
      K E.val π hπ _).mp (hfrob E hUnram π hπ)
  have hgϖ :
      g E ((Units.mk0 (π : K) hπ.ne_zero)⁻¹) =
        LocalClassFieldTheory.abelianLocalArtinMap K E.val
          ((Units.mk0 (π : K) hπ.ne_zero)⁻¹) :=
    (LocalClassFieldTheory.Universe.abelianLocalArtinMap_inverseUniformizer_residue_pow_iff
      K E.val π hπ _).mp (hgrob E hUnram π hπ)
  have hfker' := hfker E
  have hgker' := hgker E
  change (f E).toMonoidHom.ker = localNormSubgroup K E.val at hfker'
  change (g E).toMonoidHom.ker = localNormSubgroup K E.val at hgker'
  exact finiteAbelianLocalReciprocity_unramified_hom_ext
    K E.val hUnram π hπ (f E) (g E) hfker' hgker' (hfϖ.trans hgϖ.symm)

end ClassFieldTheory
