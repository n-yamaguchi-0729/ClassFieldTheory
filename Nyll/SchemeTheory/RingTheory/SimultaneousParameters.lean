/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.IntegerParameters
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Arithmetic progressions of regular horizontal specializations -/

public section

universe u v

open IsLocalRing

namespace IsLocalization.AtPrime

variable {R : Type u} [CommRing R] [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R]
    {J : Type v} [Finite J] (m : J → Ideal R) [∀ j, (m j).IsMaximal]
    (S : J → Type u) [∀ j, CommRing (S j)] [∀ j, Algebra R (S j)]
    [∀ j, IsLocalization.AtPrime (S j) (m j)] [∀ j, IsRegularLocalRing (S j)]

include m

omit [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R] in
private theorem exists_common_section (hm : Function.Injective m)
    (k : J → ℕ) (x : ∀ j, S j) :
    ∃ y : R, ∀ j, algebraMap R (S j) y - x j ∈ maximalIdeal (S j) ^ k j := by
  let I j := m j ^ k j
  have hp : Pairwise (Function.onFun IsCoprime I) := by
    intro i j h
    exact (Ideal.isCoprime_of_isMaximal (hm.ne h)).pow
  let e j := equivQuotMaximalIdealPow (m j) (S j) (k j)
  obtain ⟨a, ha⟩ := Ideal.pi_quotient_surjective hp fun j ↦
    (e j).symm (Ideal.Quotient.mk _ (x j))
  refine ⟨a, fun j ↦ Ideal.Quotient.eq.mp ?_⟩
  have h : e j (Ideal.Quotient.mk (m j ^ k j) a) = Ideal.Quotient.mk _ (x j) :=
    (e j).toEquiv.eq_symm_apply.mp (ha j)
  rwa [equivQuotMaximalIdealPow_apply_mk] at h

omit [IsDomain R] [CharZero R] in
private theorem exists_common_multiple (k : J → ℕ) :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ j, (N : S j) ∈ maximalIdeal (S j) ^ k j := by
  let := Fintype.ofFinite J
  choose p hp hn using fun j ↦ Submodule.exists_mem_ne_zero_of_ne_bot
    (m j).under_int_ne_bot_of_finiteType
  let d j := p j ^ k j
  refine ⟨∏ j, d j, Finset.prod_ne_zero_iff.mpr (fun j _ ↦ pow_ne_zero _ (hn j)), ?_⟩
  intro j
  have hj : (p j : S j) ∈ maximalIdeal (S j) := by
    change algebraMap ℤ (S j) (p j) ∈ maximalIdeal (S j)
    rw [IsScalarTower.algebraMap_apply ℤ R (S j), to_map_mem_maximal_iff (S j) (m j)]
    exact hp j
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  dsimp only [d] at ht
  rw [ht, Int.cast_mul, Int.cast_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hj _)

/-- Choose a map to affine space such that every specialization to
a tuple in a fixed integral progression has a horizontal regular branch
at each marked closed point, preserving its residue field. -/
theorem exists_simultaneous_parameters (hm : Function.Injective m) {n : ℕ}
    (hn : Cardinal.toNat (Algebra.trdeg ℤ R) = n) :
    ∃ (y : Fin n → R) (N : ℤ), N ≠ 0 ∧ ∀ (a : Fin n → ℤ) (j : J),
      ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : IsDiscreteValuationRing A)
        (_ : CharZero A) (f : S j →+* A), Function.Surjective f ∧
          ∀ i, f (algebraMap R (S j) (y i)) = ((N * a i : ℤ) : A) := by
  choose x k _ h using fun j ↦ exists_horizontal_parameters (m j) (S j) hn
  choose y hy using fun i ↦ exists_common_section m S hm k (fun j ↦ x j i)
  obtain ⟨N, hn, hv⟩ := exists_common_multiple m S k
  refine ⟨y, N, hn, fun a j ↦ ?_⟩
  let b (i : Fin n) := algebraMap R (S j) (y i) - ((N * a i : ℤ) : S j)
  have hb (i : Fin n) : b i - x j i ∈ maximalIdeal (S j) ^ k j := by
    dsimp only [b]
    rw [sub_right_comm, Int.cast_mul]
    exact Ideal.sub_mem _ (hy i j) (Ideal.mul_mem_right _ _ (hv j))
  obtain ⟨A, _, _, _, _, f, hf, he⟩ := h j b hb
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, f, hf, fun i ↦ ?_⟩
  simpa only [b, map_sub, map_intCast, sub_eq_zero] using he i

end IsLocalization.AtPrime
