/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.Definitions.LocalClassFieldTheory.FiniteAbelianLocalExtension
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.NormResidueNaturality
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UniverseArtin
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UniverseFrobenius
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteUnramified
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormQuotient
public import Nyll.ValuedFieldTheory.Ramification.GaloisValuation.IntermediateFieldRestriction

/-!
# Arithmetic Frobenius in the coherent local reciprocity family

For an unramified member of one coherent finite local Artin family, the
inverse of every uniformizer maps to the unique Galois automorphism whose
reduction is the arithmetic `q`-power Frobenius.  The uniqueness clause is
essential: residue-field behavior is a normalization of the same family,
not a separate independently chosen reciprocity map.
-/

@[expose] public section

open scoped ValuativeRel

noncomputable section

universe u

namespace ClassFieldTheory

/-- A coherent finite local reciprocity family whose inverse-uniformizer
value is characterized uniquely by arithmetic Frobenius on residues. -/
theorem finiteAbelianLocalReciprocity_family_arithmeticFrobenius
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ artin : (E : FiniteAbelianLocalExtension K) →
        Kˣ →ₜ* (E.val ≃ₐ[K] E.val),
      (∀ E : FiniteAbelianLocalExtension K,
        Function.Surjective (artin E) ∧
          (artin E).toMonoidHom.ker = E.normSubgroup) ∧
      (∀ (E F : FiniteAbelianLocalExtension K)
        (hEF : E.val ≤ F.val) (x : Kˣ) (y : E.val),
        IntermediateField.inclusion hEF ((artin E x) y) =
          (artin F x) (IntermediateField.inclusion hEF y)) ∧
      ∀ (E : FiniteAbelianLocalExtension K)
        [ValuativeRel E.val] [UniformSpace E.val] [IsUniformAddGroup E.val]
        [IsNonarchimedeanLocalField E.val]
        [Valuation.HasExtension (ValuativeRel.valuation K)
          (ValuativeRel.valuation E.val)],
        (𝓂[E.val] : Ideal 𝒪[E.val]).ramificationIdx 𝒪[K] = 1 →
        ∀ (π : 𝒪[K])
          (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K))
          (σ : E.val ≃ₐ[K] E.val),
          (∀ x : 𝒪[E.val],
            ∃ z : 𝒪[E.val],
              (z : E.val) = σ (x : E.val) ∧
                IsLocalRing.residue 𝒪[E.val] z =
                  (IsLocalRing.residue 𝒪[E.val] x) ^ Nat.card 𝓀[K]) ↔
            σ = artin E ((Units.mk0 (π : K) hπ.ne_zero)⁻¹) := by
  refine ⟨fun E => LocalClassFieldTheory.abelianLocalArtinMap K E.val,
    ?_, ?_, ?_⟩
  · intro E
    constructor
    · exact LocalClassFieldTheory.abelianLocalArtinMap_surjective K E.val
    · change
        (LocalClassFieldTheory.abelianLocalArtinMap K E.val).toMonoidHom.ker =
          LocalFieldTheory.localNormSubgroup K E.val
      exact LocalClassFieldTheory.abelianLocalArtinMap_ker K E.val
  · intro E F hEF x y
    have hrestrict := DFunLike.congr_fun
      (LocalClassFieldTheory.abelianLocalArtinMap_restrict K E.val F.val hEF) x
    change
      RamificationTheory.intermediateFieldRestrictNormalHom E.val F.val hEF
          (LocalClassFieldTheory.abelianLocalArtinMap K F.val x) =
        LocalClassFieldTheory.abelianLocalArtinMap K E.val x at hrestrict
    apply Subtype.ext
    change
      E.val.val ((LocalClassFieldTheory.abelianLocalArtinMap K E.val x) y) =
        F.val.val ((LocalClassFieldTheory.abelianLocalArtinMap K F.val x)
          (IntermediateField.inclusion hEF y))
    calc
      E.val.val ((LocalClassFieldTheory.abelianLocalArtinMap K E.val x) y) =
          E.val.val
            ((RamificationTheory.intermediateFieldRestrictNormalHom
                E.val F.val hEF
                (LocalClassFieldTheory.abelianLocalArtinMap K F.val x)) y) := by
            rw [hrestrict]
      _ = F.val.val ((LocalClassFieldTheory.abelianLocalArtinMap K F.val x)
            (IntermediateField.inclusion hEF y)) :=
          RamificationTheory.intermediateFieldRestrictNormalHom_apply_val
            E.val F.val hEF
            (LocalClassFieldTheory.abelianLocalArtinMap K F.val x) y
  · intro E _ _ _ _ _ hUnram π hπ σ
    exact
      let : LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
          K E.val := ⟨hUnram⟩
      LocalClassFieldTheory.Universe.abelianLocalArtinMap_inverseUniformizer_residue_pow_iff
        K E.val π hπ σ

end ClassFieldTheory
