module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassFieldRealization
public import Nyll.ClassFieldTheory.Theorems.ConductorsAndRayClassFields.ExistsRayArtinModulusProjection

/-!
# Ray class fields increase with the modulus

The modulus projection produces an embedding of realizations.  Normality
upgrades that embedding to literal inclusion in the fixed separable closure.
-/

public section

open scoped NumberField

noncomputable section

universe u

namespace ClassFieldTheory

/-- For `m ≤ n`, every realization of the ray class field of `m` is a
subfield of every realization of the ray class field of `n` in the fixed
separable closure. -/
theorem rayClassFieldRealization_mono_modulus
    {K : Type u} [Field K] [NumberField K]
    {m n : RayClassModulus K} (hmn : m ≤ n)
    (Rm : RayClassFieldRealization K m)
    (Rn : RayClassFieldRealization K n) :
    Rm.extension.val ≤ Rn.extension.val := by
  obtain ⟨f, _⟩ := exists_rayArtin_modulusProjection hmn Rm Rn
  let σ : Rm.extension →ₐ[K] SeparableClosure K :=
    (IntermediateField.val Rn.extension.val).comp f
  have hσ : σ.fieldRange = Rm.extension.val :=
    AlgHom.fieldRange_of_normal σ
  rw [← hσ]
  intro x hx
  obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
  exact (f y).property

end ClassFieldTheory
