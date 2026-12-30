module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.Definitions.LocalClassFieldTheory.FiniteAbelianLocalExtension
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.NormResidueNaturality
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UniverseArtin
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormQuotient
public import Nyll.ValuedFieldTheory.Ramification.GaloisValuation.IntermediateFieldRestriction

/-!
# A coherent family of finite local Artin maps

The finite-level Artin maps can be chosen simultaneously for all finite
abelian subextensions of a fixed separable closure. Their norm kernels and
restriction compatibility refer to the same family, not to independently
chosen maps for each tower. The arithmetic-Frobenius normalization is a
separate property of this family. The maps use the specified universe-polymorphic
Artin construction and retain its equality with the native map at `Type 0`.
-/

public section

noncomputable section

universe u

namespace ClassFieldTheory

/-- One family of continuous local Artin maps has the expected norm kernels
and commutes with inclusion of finite abelian subextensions. -/
theorem finiteAbelianLocalReciprocity_family
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ artin : (E : FiniteAbelianLocalExtension K) →
        Kˣ →ₜ* (E.val ≃ₐ[K] E.val),
      (∀ E : FiniteAbelianLocalExtension K,
        Function.Surjective (artin E) ∧
          (artin E).toMonoidHom.ker = E.normSubgroup) ∧
      ∀ (E F : FiniteAbelianLocalExtension K)
        (hEF : E.val ≤ F.val) (x : Kˣ) (y : E.val),
        IntermediateField.inclusion hEF ((artin E x) y) =
          (artin F x) (IntermediateField.inclusion hEF y) := by
  refine ⟨fun E => LocalClassFieldTheory.abelianLocalArtinMap K E.val, ?_, ?_⟩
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

end ClassFieldTheory
