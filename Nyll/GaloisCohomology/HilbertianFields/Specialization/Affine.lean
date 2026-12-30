/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Filter

/-!
# Affine substitutions in a Hilbert set

Translate and rescale each parameter independently. The resulting map
preserves the Hilbert filter, which allows prescribed congruences and
the clearing of fixed denominators.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField MvPolynomial Filter

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E]
  {x : ι → E} {c : ι → K}

/-- Independent affine linear substitutions preserve Hilbert points. -/
theorem IsHilbertPoint.affine (hx : IsHilbertPoint K x) (hc : ∀ i, c i ≠ 0) (d : ι → K) :
    IsHilbertPoint K (fun i => algebraMap K E (c i) * x i + algebraMap K E (d i)) := by
  let u : ι → MvPolynomial ι K := fun i => C (c i) * X i + C (d i)
  let y i := algebraMap K E (c i) * x i + algebraMap K E (d i)
  have he : (fun i => aeval x (u i)) = y := by
    funext i
    simp only [map_add, map_mul, algHom_C, aeval_X, u, y]
  change IsHilbertPoint K y
  constructor
  · apply algebraicIndependent_iff.mpr
    intro p hp
    rw [← he, ← comp_aeval_apply] at hp
    have hu := algebraicIndependent_iff.mp hx.independent _ hp
    let v : ι → MvPolynomial ι K := fun i => C (c i)⁻¹ * (X i - C (d i))
    have hv : (fun i => aeval v (u i)) = X := by
      funext i
      simp only [u, map_add, map_mul, aeval_C, aeval_X, v, algebraMap_eq]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc i), map_one, one_mul, sub_add_cancel]
    have h := congrArg (aeval v) hu
    rwa [comp_aeval_apply, hv, aeval_X_left, map_zero] at h
  · have h : adjoin K (Set.range x) = adjoin K (Set.range y) := by
      apply le_antisymm
      · apply adjoin_le_iff.mpr
        rintro _ ⟨i, rfl⟩
        let A := adjoin K (Set.range y)
        have hci := (map_ne_zero_iff _ (algebraMap K E).injective).mpr (hc i)
        have hyi : y i ∈ A := subset_adjoin K _ (Set.mem_range_self i)
        have ht := A.div_mem (A.sub_mem hyi (A.algebraMap_mem (d i))) (A.algebraMap_mem (c i))
        unfold y at ht
        rwa [add_sub_cancel_right, mul_div_cancel_left₀ _ hci] at ht
      · apply adjoin_le_iff.mpr
        rintro _ ⟨i, rfl⟩
        let A := adjoin K (Set.range x)
        exact A.add_mem (A.mul_mem (A.algebraMap_mem _) (subset_adjoin K _ ⟨i, rfl⟩))
          (A.algebraMap_mem _)
    rw [← h]
    exact hx.mem

/-- Every coordinatewise affine bijection preserves the Hilbert filter. -/
theorem tendsto_hilbertFilter_affine (hc : ∀ i, c i ≠ 0) (d : ι → K) :
    Tendsto (fun a i => c i * a i + d i) (hilbertFilter K ι) (hilbertFilter K ι) :=
  (tendsto_hilbertFilter_iff _).mpr fun _ hx => hx.affine hc d

end HilbertianFields
