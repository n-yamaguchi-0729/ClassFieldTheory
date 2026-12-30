/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSemilocalSingle

/-! # Decomposition of a Milnor character into local contributions -/

@[expose] public section

noncomputable section

universe u v w

open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.DVR

open Surface

variable {ι : Type v} [Finite ι] (A : ι → Type u) (F : Type u)
    [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)] [∀ i, IsDiscreteValuationRing (A i)]
    [Field F] [∀ i, Algebra (A i) F] [∀ i, IsFractionRing (A i) F]
    (hA : Pairwise fun i j =>
      ¬ (fractionDVF (A i) F).valuation.IsEquiv (fractionDVF (A j) F).valuation)

variable (J : ∀ i, Ideal (A i)) (hJ : ∀ i, J i ≠ ⊥)
    {C : Type w} [AddCommGroup C] (φ : K F 2 →+ C)
    (hφ : ∀ u v : Fˣ, (∀ i, u ∈ principal F (J i)) → φ (fieldPair u v) = 0)

theorem symbol_two_eq_pair (a : Fin 2 → Fˣ) : symbol a = fieldPair (a 0) (a 1) := by
  rw [fieldPair_eq]
  apply congrArg symbol
  funext k
  fin_cases k <;> rfl

omit [Finite ι] in
theorem pair_prod (s : Finset ι) (f : ι → Fˣ) (b : Fˣ) :
    fieldPair (∏ i ∈ s, f i) b = ∑ i ∈ s, fieldPair (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, fieldPair_one_left, Finset.sum_empty]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, fieldPair_mul_left, ih, Finset.sum_insert hi]

variable (l : ι → Fˣ → Fˣ)
    (hl : ∀ i x, l i x / x ∈ principal F (J i))
    (ho : ∀ i x j, j ≠ i → l i x ∈ principal F (J j))
    (ψ : ι → K F 2 →+ C)
    (hψ : ∀ i x y, ψ i (fieldPair x y) = φ (fieldPair (l i x) (l i y)))

omit [∀ i, IsDomain (A i)] [∀ i, IsDiscreteValuationRing (A i)]
    [∀ i, IsFractionRing (A i) F] [Finite ι] in
include hl ho in
theorem prod_single_lift [Fintype ι] (x : Fˣ) (i : ι) :
    (∏ j, l j x) / x ∈ principal F (J i) := by
  classical
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_div_assoc]
  refine (principal F _).mul_mem (Subgroup.prod_mem _ fun j hj => ?_) (hl i x)
  exact ho j x i (Finset.ne_of_mem_erase hj).symm

include hA hJ hφ hl ho hψ in
/-- The sum of the single-place contributions recovers the given character. -/
theorem sum_single_characters [Fintype ι] (a : K F 2) :
    φ a = ∑ i, ψ i a := by
  let f : K F 2 →+ C :=
    { toFun := fun b => ∑ i, ψ i b
      map_zero' := by simp only [map_zero, Finset.sum_const_zero]
      map_add' := by
        intro b c
        simp only [map_add, Finset.sum_add_distrib] }
  suffices φ = f from DFunLike.congr_fun this a
  apply hom_ext
  intro b
  rw [symbol_two_eq_pair]
  let x := b 0
  let y := b 1
  change φ (fieldPair x y) = ∑ i, ψ i (fieldPair x y)
  have hy (i : ι) : y / y ∈ principal F (J i) := by
    rw [div_self']
    exact Subgroup.one_mem _
  rw [← symbol_eq_of_close A F J φ hφ (prod_single_lift A F J l hl ho x) hy,
    pair_prod, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hψ, single_pair_eq A F hA J hJ φ hφ i (l i) (hl i) (ho i) x y (hy i)]

end AlgebraicGeometry.RingMilnor.DVR
