/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSemilocalSum
public import Mathlib.Algebra.BigOperators.Finprod

/-! # Characters of finitely many congruence quotients

Weak approximation decomposes a character annihilating the
simultaneous principal subgroup as the sum of its local
characters. The formula on single-place lifts characterizes
the individual terms. -/

@[expose] public section

noncomputable section

universe u v w

open scoped nonZeroDivisors
open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.BranchNorm

open DVR Additive

variable {ι : Type v} [Finite ι] (A : ι → Type u) (F : Type u)
    [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)] [∀ i, IsDiscreteValuationRing (A i)]
    [Field F] [∀ i, Algebra (A i) F] [∀ i, IsFractionRing (A i) F]
    (hA : Pairwise fun i j =>
      ¬ (fractionDVF (A i) F).valuation.IsEquiv (fractionDVF (A j) F).valuation)
    (J : ∀ i, Ideal (A i)) (hJ : ∀ i, J i ≠ ⊥)
    {C : Type w} [AddCommGroup C] (φ : Additive Fˣ →+ C)
    (hφ : ∀ x : Fˣ, (∀ i, x ∈ principal F (J i)) → φ (ofMul x) = 0)

include hA hJ hφ in
theorem exists_local_characters :
    ∃ ψ : ι → Additive Fˣ →+ C,
      (∀ (i : ι) (x : Fˣ), x ∈ principal F (J i) → ψ i (ofMul x) = 0) ∧
      (∀ x, (∑ᶠ i, ψ i x) = φ x) ∧
      ∀ (i : ι) (x b : Fˣ), b / x ∈ principal F (J i) →
        (∀ j ≠ i, b ∈ principal F (J j)) → ψ i (ofMul x) = φ (ofMul b) := by
  classical
  choose l hl ho using exists_single_lift A F hA J hJ
  have eq (x y : Fˣ) (h : ∀ i, x / y ∈ principal F (J i)) :
      φ (ofMul x) = φ (ofMul y) := by
    rw [← sub_eq_zero, ← map_sub, ← ofMul_div]
    exact hφ _ h
  have agree (i) (x b : Fˣ) (hx : b / x ∈ principal F (J i))
      (hb : ∀ j ≠ i, b ∈ principal F (J j)) : φ (ofMul (l i x)) = φ (ofMul b) := by
    apply eq
    intro j
    by_cases h : j = i
    · subst j
      have e := (principal F _).div_mem (hl i x) hx
      rwa [div_div_div_cancel_right] at e
    · exact (principal F _).div_mem (ho i x j h) (hb j h)
  let ψ (i) : Additive Fˣ →+ C :=
    { toFun := fun x => φ (ofMul (l i x.toMul))
      map_zero' := (agree i 1 1 (by rw [div_self']; exact one_mem _) (fun _ _ => one_mem _)).trans
        (map_zero φ)
      map_add' := fun x y =>
        (eq _ _ (single_lift_mul A F J i (l i) (hl i) (ho i) x.toMul y.toMul)).trans
          (map_add φ _ _) }
  refine ⟨ψ, ?_, ?_, agree⟩
  · intro i x hx
    exact (agree i x 1 (by rw [one_div]; exact inv_mem hx) (fun _ _ => one_mem _)).trans
      (map_zero φ)
  · intro x
    let := Fintype.ofFinite ι
    rw [finsum_eq_sum_of_fintype]
    have e := eq _ _ (prod_single_lift A F J l hl ho x.toMul)
    rw [ofMul_prod, map_sum] at e
    exact e

end AlgebraicGeometry.RingMilnor.BranchNorm
