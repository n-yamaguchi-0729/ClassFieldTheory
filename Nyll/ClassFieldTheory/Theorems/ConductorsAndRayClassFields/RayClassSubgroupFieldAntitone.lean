/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassSubgroupRealization
public import Nyll.ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayClassSubgroupEmbedding

/-!
# Inclusion of ray-class subgroup class fields

The fields are intermediate fields of one fixed separable closure, so the
conclusion is literal inclusion rather than merely an abstract embedding.
-/

@[expose] public section

open scoped NumberField

noncomputable section

universe u

namespace ClassFieldTheory

/-- For one modulus, a larger ray-class subgroup gives a smaller class
field inside the fixed separable closure.  This holds for any choices of
Frobenius-normalized realizations. -/
theorem rayClassSubgroupField_antitone
    (K : Type u) [Field K] [NumberField K]
    (m : RayClassModulus K)
    {H J : Subgroup (RayClassGroup m)} (hHJ : H ≤ J)
    (RH : RayClassSubgroupRealization K m H)
    (RJ : RayClassSubgroupRealization K m J) :
    RJ.extension.val ≤ RH.extension.val := by
  obtain ⟨f, _⟩ :=
    exists_rayClassSubgroupEmbedding_artinNaturality K m hHJ RH RJ
  let σ : RJ.extension →ₐ[K] SeparableClosure K :=
    (IntermediateField.val RH.extension.val).comp f
  have hσ : σ.fieldRange = RJ.extension.val :=
    AlgHom.fieldRange_of_normal σ
  rw [← hσ]
  intro x hx
  obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
  exact (f y).property

end ClassFieldTheory
