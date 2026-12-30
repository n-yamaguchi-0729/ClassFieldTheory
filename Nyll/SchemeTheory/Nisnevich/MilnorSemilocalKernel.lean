/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSemilocalSum

/-! # The congruence kernel for finitely many independent valuations -/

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

variable (I : ∀ i, Ideal (A i)) (hI : ∀ i, I i ≠ ⊥)
    {C : Type w} [AddCommGroup C] (φ : K F 2 →+ C)
    (hφ : ∀ u v : Fˣ, (∀ i, u ∈ principal F (I i)) →
      (∀ i, v ∈ principal F (⊤ : Ideal (A i))) → φ (fieldPair u v) = 0)

theorem fractionCongruence_le_pair_ker {R : Type u} [CommRing R] [Algebra R F] (L : Ideal R)
    (h : ∀ u v : Fˣ, u ∈ principal F L → v ∈ principal F (⊤ : Ideal R) →
      φ (fieldPair u v) = 0) : fractionCongruence F L 2 ≤ φ.ker := by
  rw [fractionCongruence, AddSubgroup.map_le_iff_le_comap, congruence_le_iff]
  intro a i hi
  rw [AddSubgroup.mem_comap, AddMonoidHom.mem_ker, map_symbol, symbol_two_eq_pair]
  let u := unitInField R F
  have hp : u (a i) ∈ principal F L := (mem_principal _ _ _).mpr ⟨_, hi, rfl⟩
  have ht (j : Fin 2) : u (a j) ∈ principal F (⊤ : Ideal R) :=
    (mem_principal _ _ _).mpr ⟨a j, Submodule.mem_top, rfl⟩
  change φ (fieldPair (u (a 0)) (u (a 1))) = 0
  fin_cases i
  · exact h _ _ hp (ht 1)
  · rw [fieldPair_swap, map_neg, neg_eq_zero]
    exact h _ _ hp (ht 0)

theorem pair_mem_fractionCongruence {R : Type u} [CommRing R] [Algebra R F]
    (L : Ideal R) {x y : Fˣ} (hx : x ∈ principal F L)
    (hy : y ∈ principal F (⊤ : Ideal R)) : fieldPair x y ∈ fractionCongruence F L 2 := by
  obtain ⟨u, hu, heu⟩ := (mem_principal _ _ _).mp hx
  obtain ⟨v, _, hev⟩ := (mem_principal _ _ _).mp hy
  refine ⟨symbol ![u, v], symbol_mem_congruence L _ 0 hu, ?_⟩
  rw [map_symbol, symbol_two_eq_pair]
  exact congrArg₂ fieldPair (Units.ext heu) (Units.ext hev)

include hA hI hφ in
/-- Vanishing for pairs of a simultaneous principal unit and a simultaneous
unit implies vanishing on the intersection of all local congruence groups. -/
theorem character_zero_of_local_congruences (a : K F 2)
    (ha : ∀ i, a ∈ fractionCongruence F (I i) 2) : φ a = 0 := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨J, hJ, hle, h⟩ := exists_uniform_symbol_depth A F hA I hI φ hφ
  choose l hl ho using exists_single_lift A F hA J hJ
  choose ψ hψ using fun i => exists_single_character A F hA J hJ φ h i (l i) (hl i) (ho i)
  rw [sum_single_characters A F hA J hJ φ h l hl ho ψ hψ]
  apply Finset.sum_eq_zero
  intro i _
  suffices fractionCongruence F (I i) 2 ≤ (ψ i).ker from this (ha i)
  apply fractionCongruence_le_pair_ker
  intro u v hu hv
  rw [hψ]
  apply hφ
  · intro j
    by_cases he : j = i
    · subst j
      have h' := (principal F (I i)).mul_mem (principal_mono F (hle i) (hl i u)) hu
      rwa [div_mul_cancel] at h'
    exact principal_mono F (hle j) (ho i u j he)
  · intro j
    by_cases he : j = i
    · subst j
      have h' := (principal F (⊤ : Ideal (A i))).mul_mem (principal_mono F le_top (hl i v)) hv
      rwa [div_mul_cancel] at h'
    exact principal_mono F le_top (ho i v j he)

include hA hI in
/-- Generation of the intersection by symbols with simultaneous unit conditions. -/
theorem mem_closure_of_local_congruences (a : K F 2)
    (ha : ∀ i, a ∈ fractionCongruence F (I i) 2) :
    a ∈ AddSubgroup.closure {z : K F 2 | ∃ u v : Fˣ, (∀ i, u ∈ principal F (I i)) ∧
      (∀ i, v ∈ principal F (⊤ : Ideal (A i))) ∧ fieldPair u v = z} := by
  refine (QuotientAddGroup.eq_zero_iff _).mp
    (character_zero_of_local_congruences A F hA I hI (QuotientAddGroup.mk' _) ?_ a ha)
  intro u v hu hv
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨u, v, hu, hv, rfl⟩)

end AlgebraicGeometry.RingMilnor.DVR
