module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Minpoly.ConjRootClass

/-! # The evaluated derivative of a Galois primitive polynomial -/

@[expose] public section

open Polynomial IntermediateField

namespace RamificationTheory

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- The derivative evaluated at a primitive element is the product of its differences
from the other Galois conjugates. -/
theorem aeval_derivative_minpoly_eq_prod_galois_displacements [DecidableEq (L ≃ₐ[K] L)]
    {x : L} (hx : K⟮x⟯ = ⊤) :
    aeval x (derivative (minpoly K x)) = ∏ σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), (x - σ x) := by
  classical
  let factor : (L ≃ₐ[K] L) → L[X] := fun σ => X - C (σ x)
  let rest := ∏ σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), factor σ
  have split : (minpoly K x).map (algebraMap K L) = (X - C x) * rest := by
    have identity : factor 1 = X - C x := rfl
    unfold rest
    rw [← identity, Finset.mul_prod_erase _ factor (Finset.mem_univ 1),
      ← ConjRootClass.minpoly_mk, ConjRootClass.minpoly.map_eq_prod]
    symm
    refine Finset.prod_bij (fun σ _ => σ x) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro σ _
      simp only [Set.mem_toFinset, ConjRootClass.mem_carrier, ConjRootClass.mk_eq_mk,
        isConjRoot_iff_exists_algEquiv]
      exact ⟨σ, rfl⟩
    · intro σ _ τ _ equal
      apply AlgEquiv.coe_toAlgHom_injective
      apply AlgHom.ext_of_adjoin_eq_top
        ((adjoin_eq_top_iff_of_isAlgebraic fun z _ => IsAlgebraic.of_finite K z).mp hx)
      exact Set.eqOn_singleton.mpr equal
    · intro y hy
      simp only [Set.mem_toFinset, ConjRootClass.mem_carrier, ConjRootClass.mk_eq_mk,
        isConjRoot_iff_exists_algEquiv] at hy
      obtain ⟨σ, eq⟩ := hy
      exact ⟨σ, Finset.mem_univ _, eq⟩
  rw [← eval_map_algebraMap, ← derivative_map, split, derivative_mul, derivative_X_sub_C]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
    one_mul, add_zero, rest, eval_prod, factor]

end RamificationTheory
