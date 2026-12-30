/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSemilocalDepth

/-! # Disjoint local supports in a Milnor symbol

At each valuation at least one entry is congruent to one. Choose a multiplier
making the other entry small, both before and after multiplying. Each of four
pairs can then be approximated by a Steinberg pair. Subtracting the resulting
identities kills the original symbol.
-/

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

section One

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R F] [IsFractionRing R F]

theorem exists_small_multiples (L : Ideal R) (hL : L ≠ ⊥) (a : Fˣ) :
    ∃ r : Fˣ, ∀ x : Fˣ, x = 1 ∨ x = a → ∃ y : Fˣ,
      (y : F) + ↑(x * r) = 1 ∧ y ∈ principal F L := by
  obtain ⟨d, hd⟩ := exists_small_multiple R F L hL a
  have h := hd d (by rw [div_self']; exact Subgroup.one_mem _)
  refine ⟨d, fun x hx => ?_⟩
  rcases hx with rfl | rfl
  · rw [one_mul]
    exact h.1
  · exact h.2

theorem exists_local_rectangle (L : Ideal R) (hL : L ≠ ⊥) (a b : Fˣ)
    (h : a ∈ principal F L ∨ b ∈ principal F L) :
    ∃ r s : Fˣ, ∀ x y : Fˣ, x = 1 ∨ x = a → y = 1 ∨ y = b →
      ∃ u v : Fˣ, (u : F) + v = 1 ∧ x * r / u ∈ principal F L ∧
        y * s / v ∈ principal F L := by
  rcases h with ha | hb
  · obtain ⟨s, hs⟩ := exists_small_multiples F L hL b
    refine ⟨1, s, fun x y hx hy => ?_⟩
    obtain ⟨u, hu, hu'⟩ := hs y hy
    refine ⟨u, y * s, hu, (principal F L).div_mem ?_ hu', ?_⟩
    · rw [mul_one]
      exact hx.elim (fun h => h.symm ▸ Subgroup.one_mem _) fun h => h.symm ▸ ha
    · rw [div_self']
      exact Subgroup.one_mem _
  · obtain ⟨r, hr⟩ := exists_small_multiples F L hL a
    refine ⟨r, 1, fun x y hx hy => ?_⟩
    obtain ⟨v, hv, hv'⟩ := hr x hx
    refine ⟨x * r, v, (add_comm _ _).trans hv, ?_, (principal F L).div_mem ?_ hv'⟩
    · rw [div_self']
      exact Subgroup.one_mem _
    · rw [mul_one]
      exact hy.elim (fun h => h.symm ▸ Subgroup.one_mem _) fun h => h.symm ▸ hb

end One

omit [Finite ι] [∀ i, IsDomain (A i)] [∀ i, IsDiscreteValuationRing (A i)]
    [∀ i, IsFractionRing (A i) F] in
include hφ in
theorem symbol_eq_of_close {a b c d : Fˣ} (ha : ∀ i, a / c ∈ principal F (J i))
    (hb : ∀ i, b / d ∈ principal F (J i)) : φ (fieldPair a b) = φ (fieldPair c d) := by
  have h₁ := hφ _ b ha
  have h₂ := hφ _ c hb
  rw [fieldPair_div_left, map_sub, sub_eq_zero] at h₁
  rw [fieldPair_swap, fieldPair_div_right, map_neg, neg_eq_zero, map_sub, sub_eq_zero] at h₂
  exact h₁.trans h₂

include hA hJ hφ in
theorem symbol_zero_of_near_steinberg (a b : Fˣ)
    (h : ∀ i, ∃ u v : Fˣ, (u : F) + v = 1 ∧ a / u ∈ principal F (J i) ∧
      b / v ∈ principal F (J i)) : φ (fieldPair a b) = 0 := by
  by_cases hi : Nonempty ι
  · choose u v huv hu hv using h
    obtain ⟨x, y, he, hx, hy⟩ := exists_steinberg_pair A F hA J hJ u v huv
    have h₁ (i : ι) : a / x ∈ principal F (J i) := by
      simpa only [div_div_div_cancel_right] using (principal F (J i)).div_mem (hu i) (hx i)
    have h₂ (i : ι) : b / y ∈ principal F (J i) := by
      simpa only [div_div_div_cancel_right] using (principal F (J i)).div_mem (hv i) (hy i)
    rw [symbol_eq_of_close A F J φ hφ h₁ h₂, fieldPair_steinberg _ _ he, map_zero]
  · exact hφ a b fun i => (hi ⟨i⟩).elim

include hA hJ hφ in
/-- Symbols whose two entries have disjoint support in the product of local
congruence quotients vanish. -/
theorem symbol_zero_of_disjoint (a b : Fˣ)
    (hab : ∀ i, a ∈ principal F (J i) ∨ b ∈ principal F (J i)) :
    φ (fieldPair a b) = 0 := by
  choose r s h using fun i => exists_local_rectangle F (J i) (hJ i) a b (hab i)
  obtain ⟨t, ht⟩ := exists_forall_div_mem_principal A F hA J hJ r
  obtain ⟨w, hw⟩ := exists_forall_div_mem_principal A F hA J hJ s
  have he (x y : Fˣ) (hx : x = 1 ∨ x = a) (hy : y = 1 ∨ y = b) :
      φ (fieldPair (x * t) (y * w)) = 0 := by
    apply symbol_zero_of_near_steinberg A F hA J hJ φ hφ
    intro i
    obtain ⟨u, v, he, hu, hv⟩ := h i x y hx hy
    refine ⟨u, v, he, ?_, ?_⟩
    · rw [show x * t / u = t / r i * (x * r i / u) by
        rw [← mul_div_assoc, mul_left_comm, div_mul_cancel]]
      exact (principal F _).mul_mem (ht i) hu
    · rw [show y * w / v = w / s i * (y * s i / v) by
        rw [← mul_div_assoc, mul_left_comm, div_mul_cancel]]
      exact (principal F _).mul_mem (hw i) hv
  have h₀ := he 1 1 (.inl rfl) (.inl rfl)
  have h₁ := he a 1 (.inr rfl) (.inl rfl)
  have h₂ := he 1 b (.inl rfl) (.inr rfl)
  have h₃ := he a b (.inr rfl) (.inr rfl)
  rw [one_mul, one_mul] at h₀
  rw [one_mul, fieldPair_mul_left, map_add, h₀, add_zero] at h₁
  rw [one_mul] at h₂
  rwa [fieldPair_mul_left, map_add, h₂, add_zero, fieldPair_mul_right, map_add,
    h₁, add_zero] at h₃

end AlgebraicGeometry.RingMilnor.DVR
