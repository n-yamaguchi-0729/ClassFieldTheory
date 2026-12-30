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
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ValuationExactSequence
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteUnramified
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormQuotient
public import Nyll.ValuedFieldTheory.Ramification.GaloisValuation.IntermediateFieldRestriction

/-!
# Frobenius normalization of one coherent finite local reciprocity family

The same family has norm kernels and restriction compatibility, and at each
unramified valued realization sends an inverse uniformizer to arithmetic
Frobenius on the residue field. The local-field structures on an intermediate
field are explicit because the chosen separable closure does not currently
carry a canonical valued-field structure in the public definitions.
-/

@[expose] public section

open scoped ValuativeRel

noncomputable section

universe u

namespace ClassFieldTheory

/-- One coherent family of finite local Artin maps is normalized by arithmetic
Frobenius at every unramified valued realization of a member. The valuation
of the member must extend the valuation of `K`. -/
theorem finiteAbelianLocalReciprocity_family_unramifiedNormalization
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
          (x : 𝒪[E.val]),
          ∃ z : 𝒪[E.val],
            (z : E.val) =
                (artin E ((Units.mk0 (π : K) hπ.ne_zero)⁻¹)) (x : E.val) ∧
              IsLocalRing.residue 𝒪[E.val] z =
                (IsLocalRing.residue 𝒪[E.val] x) ^ Nat.card 𝓀[K] := by
  refine ⟨fun E => LocalClassFieldTheory.abelianLocalArtinMap K E.val, ?_, ?_, ?_⟩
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
  · intro E _ _ _ _ _ hUnram π hπ x
    have : LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
        K E.val := ⟨hUnram⟩
    let u : Kˣ := Units.mk0 (π : K) hπ.ne_zero
    have hvalUnit :
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
            (Additive.ofMul u) = -1 :=
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_uniformizerFieldUnit
        K π hπ
    have hval :
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
            (Additive.ofMul (u⁻¹)) = 1 := by
      calc
        _ = -LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
            (Additive.ofMul u) := by
              change
                LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
                    (-(Additive.ofMul u)) = _
              exact
                LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_neg
                  K (Additive.ofMul u)
        _ = 1 := by rw [hvalUnit]; norm_num
    simpa only [u] using
      (LocalClassFieldTheory.Universe.abelianLocalArtinMap_inverseUniformizer_residue_pow
        K E.val (u⁻¹) hval x)

end ClassFieldTheory
