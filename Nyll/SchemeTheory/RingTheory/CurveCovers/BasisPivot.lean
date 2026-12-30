/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! # Replacing a basis vector at a unit coefficient -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Submodule

/-- Replace one element of a finite basis by a vector having unit coefficient
at that element. All other basis elements stay unchanged. -/
theorem basis_pivot {R M ι : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M]
    [Module R M] [Finite ι] (b : Module.Basis ι R M) (i : ι) (x : M)
    (hx : IsUnit (b.repr x i)) :
    ∃ e : Module.Basis ι R M, e i = x ∧ ∀ j, j ≠ i → e j = b j := by
  classical
  let := Fintype.ofFinite ι
  let v := Function.update (⇑b) i x
  let L := span R (Set.range v)
  have hv (j : ι) : v j ∈ L := subset_span ⟨j, rfl⟩
  have ho (j : ι) (hj : j ≠ i) : b j ∈ L := by simpa [v, hj] using hv j
  have hi : b i ∈ L := by
    have hx' : x ∈ L := by simpa [v] using hv i
    have hs : ∑ j ∈ Finset.univ.erase i, b.repr x j • b j ∈ L :=
      sum_mem fun j hj ↦ L.smul_mem _ (ho j (Finset.mem_erase.mp hj).1)
    have ht : b.repr x i • b i ∈ L := by
      rw [eq_sub_of_add_eq ((Finset.add_sum_erase _ _ (Finset.mem_univ i)).trans (b.sum_repr x))]
      exact L.sub_mem hx' hs
    obtain ⟨u, hu⟩ := hx
    rw [← hu] at ht
    simpa [← mul_smul] using L.smul_mem (↑u⁻¹ : R) ht
  have h : ⊤ ≤ L := by
    rw [← b.span_eq]
    apply span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · exact hj.symm ▸ hi
    · exact ho j hj
  let e := basisOfTopLeSpanOfCardEqFinrank v h (Module.finrank_eq_card_basis b).symm
  have he : ⇑e = v := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  exact ⟨e, by rw [he]; simp only [Function.update_self, v], fun j hj ↦ by
      rw [he]
      simp only [ne_eq, hj, not_false_eq_true, Function.update_of_ne, v]⟩

end Algebra.CurveCovers
