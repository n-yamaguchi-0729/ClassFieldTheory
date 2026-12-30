/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.RegularParameters
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.LocalRing.Quotient

/-! # Finite precision for a regular curve through a closed point -/

public section

universe u

open IsLocalRing

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {n : ℕ}

omit [IsRegularLocalRing R] in
private theorem span_le_sup_of_close {x y : Fin n → R} (I : Ideal R)
    (h : ∀ i, x i - y i ∈ I) :
    Ideal.span (Set.range x) ≤ Ideal.span (Set.range y) ⊔ I := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_sup.mpr ⟨y i, Ideal.subset_span (Set.mem_range_self i),
    x i - y i, h i, add_sub_cancel _ _⟩

private theorem parameters_of_close (x y : Fin n → R) (t : R)
    (h : Ideal.span (Set.range x) ⊔ Ideal.span {t} = maximalIdeal R)
    (hc : ∀ i, y i - x i ∈ maximalIdeal R ^ 2) :
    Ideal.span (Set.range y) ⊔ Ideal.span {t} = maximalIdeal R := by
  let m := maximalIdeal R
  let J := Ideal.span (Set.range y) ⊔ Ideal.span {t}
  have hs : Ideal.span (Set.range x) ≤ J ⊔ m ^ 2 :=
    (span_le_sup_of_close _ fun i ↦ (Ideal.neg_mem_iff _).mp
      (by rw [neg_sub]; exact hc i)).trans (sup_le_sup_right le_sup_left _)
  apply le_antisymm
  · have hn := span_le_sup_of_close _ hc
    exact sup_le (hn.trans (sup_le (le_sup_left.trans h.le)
      (Ideal.pow_le_self two_ne_zero))) (le_sup_right.trans h.le)
  · apply Submodule.le_of_le_smul_of_le_jacobson (I := m) (IsNoetherian.noetherian _)
      (ringJacobson_eq_maximalIdeal R).ge
    rw [smul_eq_mul, ← pow_two]
    exact h.ge.trans (sup_le hs (le_sup_right.trans le_sup_left))

/-- The equations can be changed by arbitrary high-order terms at the
closed point, without losing regularity or containment of the generic
point in the prescribed principal open. -/
theorem exists_stable_parameters (hd : ringKrullDim R = ↑n + 1) (s : R) (hs : s ≠ 0) :
    ∃ (x : Fin n → R) (m : ℕ), 2 ≤ m ∧ ∀ y : Fin n → R,
      (∀ i, y i - x i ∈ maximalIdeal R ^ m) →
      ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : IsDiscreteValuationRing A)
        (f : R →+* A), Function.Surjective f ∧ f s ≠ 0 ∧ ∀ i, f (y i) = 0 := by
  obtain ⟨x, t, hx, hx'⟩ := exists_curve_parameters hd s hs
  let I := Ideal.span (Set.range x)
  obtain ⟨_, _⟩ := dvr_of_curve_parameters hd x t hx
  let q := Ideal.Quotient.mk I
  have hm := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (R ⧸ I))
    (maximalIdeal.isMaximal _).ne_top
  obtain ⟨k, hk⟩ : ∃ k : ℕ, s ∉ I ⊔ maximalIdeal R ^ k := by
    by_contra! h
    apply hx'
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q s ∈ (⊥ : Ideal (R ⧸ I))
    rw [← hm, Submodule.mem_iInf]
    intro k
    have he := Ideal.mem_map_of_mem q (h k)
    rw [Ideal.map_sup, Ideal.map_mk_eq_bot_of_le (le_refl I), bot_sup_eq, Ideal.map_pow,
      map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective] at he
    exact he
  refine ⟨x, max k 2, le_max_right _ _, fun y hy ↦ ?_⟩
  have ht := parameters_of_close x y t hx
    (fun i ↦ Ideal.pow_le_pow_right (le_max_right _ _) (hy i))
  obtain ⟨_, _⟩ := dvr_of_curve_parameters hd y t ht
  let J := Ideal.span (Set.range y)
  refine ⟨R ⧸ J, inferInstance, inferInstance, inferInstance, Ideal.Quotient.mk J,
    Ideal.Quotient.mk_surjective, ?_, fun i ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_range_self i))⟩
  exact fun he ↦ hk (span_le_sup_of_close _ (fun i ↦
    Ideal.pow_le_pow_right (le_max_left _ _) (hy i)) (Ideal.Quotient.eq_zero_iff_mem.mp he))

end IsRegularLocalRing
