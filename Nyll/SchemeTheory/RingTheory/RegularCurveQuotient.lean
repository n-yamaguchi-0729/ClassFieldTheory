/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.RingTheory.RegularLocalRing.Colimit
public import StacksFrontier.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Regular

/-! # A regular one-dimensional local quotient through a prescribed open -/

public section

universe u

open IsLocalRing

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

/-- Cut by a parameter avoiding the components of a given divisor.
This also works with finite residue field. -/
theorem exists_parameter_avoiding (hd : 1 < ringKrullDim R) {s : R} (hs : s ≠ 0) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ s ∉ Ideal.span {x} := by
  classical
  have : IsDomain R := isDomain R
  let I := Ideal.span ({s} : Set R)
  let m := maximalIdeal R
  let S : Set (Ideal R) := insert (m ^ 2) I.minimalPrimes
  have hf : S.Finite := I.finite_minimalPrimes_of_isNoetherianRing.insert _
  have hp : ∀ J ∈ S, J ≠ m ^ 2 → J ≠ m ^ 2 → J.IsPrime := by
    rintro J (h | h) hn _
    · exact (hn h).elim
    · exact h.isPrime
  have ht : m ^ 2 ≠ ⊤ := fun h ↦ (maximalIdeal.isMaximal R).ne_top
    (top_le_iff.mp (h ▸ (Ideal.pow_le_self (I := m) two_ne_zero)))
  have hd' : ¬ m.height ≤ 1 := by
    intro h
    exact hd.not_ge (maximalIdeal_height_eq_ringKrullDim.symm.trans_le (by exact_mod_cast h))
  have hm : m ∉ S := by
    rintro (he | he)
    · have h : m = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson m _
        (IsNoetherian.noetherian _) (by rw [smul_eq_mul, ← pow_two]; exact he.le)
        (ringJacobson_eq_maximalIdeal R).ge
      exact hd' (by rw [h]; simp only [Ideal.height_bot, zero_le])
    · exact hd' (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I m he)
  obtain ⟨x, hxm, hx⟩ := Set.not_subset.mp
    ((Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite (M := m) hf (m ^ 2) (m ^ 2)
      hp ht ht).not.mpr hm)
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hx
  have hx2 : x ∉ m ^ 2 := hx _ (Or.inl rfl)
  refine ⟨x, hxm, hx2, ?_⟩
  intro h
  have := Stacks.RegularLocalRing.DirectedColimit.isRegularLocalRing_quotient_span_singleton
    hxm hx2
  have : (Ideal.span {x}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp (isDomain (R ⧸ Ideal.span {x}))
  have hi : I ≤ Ideal.span {x} := (Ideal.span_singleton_le_iff_mem _).mpr h
  have hh : (Ideal.span {x}).height ≤ I.height :=
    (Ideal.height_span_singleton_le_one (mem_nonunits_iff.mp hxm)).trans
      (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hs))
  exact hx _ (Or.inr (Ideal.mem_minimalPrimes_of_height_le hi hh))
    (Ideal.subset_span (Set.mem_singleton x))


private theorem exists_dvr_aux (n : ℕ) (hd : ringKrullDim R = ↑n + 1)
    (s : R) (hs : s ≠ 0) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : IsDiscreteValuationRing A)
      (φ : R →+* A), Function.Surjective φ ∧ φ s ≠ 0 := by
  induction n generalizing R with
  | zero =>
    rw [Nat.cast_zero, zero_add] at hd
    obtain ⟨hR, hV⟩ := ((isDiscreteValuationRing_tfae R).out 3 1).mp
      (show IsRegularLocalRing R ∧ ringKrullDim R = 1 from ⟨inferInstance, hd⟩)
    exact ⟨R, inferInstance, hR, hV, RingHom.id R, Function.surjective_id, hs⟩
  | succ n ih =>
    have hd' : 1 < ringKrullDim R := by
      rw [hd, ENat.WithBot.lt_add_one_iff]
      exact_mod_cast (Nat.succ_pos n)
    obtain ⟨x, hxm, hx2, hx⟩ := exists_parameter_avoiding hd' hs
    have := Stacks.RegularLocalRing.DirectedColimit.isRegularLocalRing_quotient_span_singleton
      hxm hx2
    have : IsDomain R := isDomain R
    let I := Ideal.span ({x} : Set R)
    have he : ringKrullDim (R ⧸ I) = ↑n + 1 := by
      apply ENat.WithBot.add_one_cancel.mp
      rw [ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero (x := x)
          (fun h ↦ hx2 (by rw [h]; exact Submodule.zero_mem _))) hxm,
        hd, Nat.cast_succ]
    obtain ⟨A, _, _, _, g, hg, he'⟩ := ih he (Ideal.Quotient.mk I s)
      (fun h ↦ hx (Ideal.Quotient.eq_zero_iff_mem.mp h))
    exact ⟨A, inferInstance, inferInstance, inferInstance, g.comp (Ideal.Quotient.mk I),
      hg.comp Ideal.Quotient.mk_surjective, he'⟩

/-- A one-dimensional regular quotient avoiding any prescribed nonzero element.
Surjectivity gives an isomorphism on residue fields. -/
theorem exists_dvr_quotient (hd : 0 < ringKrullDim R) (s : R) (hs : s ≠ 0) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : IsDiscreteValuationRing A)
      (φ : R →+* A), Function.Surjective φ ∧ φ s ≠ 0 := by
  have he := spanFinrank_maximalIdeal (R := R)
  have hn : 0 < (maximalIdeal R).spanFinrank := by
    rw [← he] at hd
    exact_mod_cast hd
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact exists_dvr_aux n (by rw [← he, hn', Nat.cast_succ]) s hs

end IsRegularLocalRing
