/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceShiftScale

/-! # Proper intersection and shifted denominators

When a nonzero germ has no common prime component with a denominator
or its numerator, the ideal of intersection contains a power of the
maximal ideal. This works without factoring the germ into prime elements.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R] [IsNoetherianRing R]
    {a b n : R}

theorem exists_heightOne_mem (hb : b ≠ 0) (hu : ¬ IsUnit b) :
    ∃ p : HeightOnePrime R, b ∈ p.val.asIdeal := by
  obtain ⟨p, hp, _⟩ := Ideal.exists_minimalPrimes_le
    (((maximalIdeal R).span_singleton_le_iff_mem).mpr (mem_nonunits_iff.mpr hu))
  have h1 := Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr hb)
  exact ⟨⟨⟨p, hp.isPrime⟩, le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp)
    (h1.trans (Ideal.height_mono hp.le))⟩, hp.le (Ideal.mem_span_singleton_self b)⟩

variable (hdim : ringKrullDim R = 2)

include hdim in
theorem exists_pow_le_proper_intersection (hb : b ≠ 0)
    (h : ∀ p : HeightOnePrime R, b ∈ p.val.asIdeal → a ∉ p.val.asIdeal) :
    ∃ k : ℕ, maximalIdeal R ^ k ≤ Ideal.span {b} ⊔ Ideal.span {a} := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (IsNoetherian.noetherian _)
  rw [Ideal.radical_eq_sInf, le_sInf_iff]
  rintro q ⟨hle, hq⟩
  by_contra hn
  have hu := Ideal.height_strict_mono_of_isPrime_of_isPrime
    ((le_maximalIdeal_of_isPrime q).lt_of_not_ge hn)
  have hm : (maximalIdeal R).height = 2 :=
    WithBot.coe_injective (maximalIdeal_height_eq_ringKrullDim.trans hdim)
  rw [hm, ← one_add_one_eq_two] at hu
  have hl := Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_ne_zero.mpr hb)
  have he : q.height = 1 := le_antisymm ((ENat.lt_add_one_iff (by decide)).mp hu)
    (hl.trans (Ideal.height_mono (le_sup_left.trans hle)))
  exact h ⟨⟨q, hq⟩, he⟩ ((le_sup_left.trans hle) (Ideal.mem_span_singleton_self b))
    ((le_sup_right.trans hle) (Ideal.mem_span_singleton_self a))

include hdim in
theorem exists_proper_shift_precision (J : Ideal R) (hn : n ∈ J) (hb : b ≠ 0) (hu : ¬ IsUnit b)
    (ha : ∀ p : HeightOnePrime R, b ∈ p.val.asIdeal → a * (a + n) ∉ p.val.asIdeal) (s : Rˣ) :
    ∃ m : ℕ, ∀ d : R, d - (a * s + b) ∈ maximalIdeal R ^ m →
      d ≠ 0 ∧ d + n * s ≠ 0 ∧
      ∃ r c l : Rˣ, (l : R) - 1 ∈ J ∧
        a * s + b * r = d * c ∧
        a * s + n * s + b * r = (d + n * s) * c * l := by
  have hs (p : HeightOnePrime R) (h : b ∈ p.val.asIdeal) :
      a * s * (a * s + n * s) ∉ p.val.asIdeal := by
    rw [← add_mul, mul_mul_mul_comm]
    exact p.val.isPrime.mul_notMem (ha p h) (Ideal.notMem_of_isUnit _ (s.isUnit.mul s.isUnit))
  obtain ⟨k, hk⟩ := exists_pow_le_proper_intersection hdim hb hs
  refine ⟨k + 1, fun d hd => ?_⟩
  have h := mul_le_mul_left hk (maximalIdeal R)
  rw [← pow_succ, ← Ideal.add_eq_sup, add_mul, Ideal.add_eq_sup] at h
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (h hd)
  obtain ⟨t, ht, rfl⟩ := Ideal.mem_span_singleton_mul.mp hx
  obtain ⟨e, he, rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
  obtain ⟨r, c, l, hl, er, ec⟩ :=
    exists_shift_factors J (J.mul_mem_right (s : R) hn) ht he hxy
  obtain ⟨p, hp⟩ := exists_heightOne_mem hb hu
  refine ⟨?_, ?_, r, c, l, hl, er, ec⟩
  · intro hd
    rw [hd, zero_mul, add_eq_zero_iff_eq_neg] at er
    exact hs p hp (Ideal.mul_mem_right _ _ (er.symm ▸
      p.val.asIdeal.neg_mem (p.val.asIdeal.mul_mem_right _ hp)))
  · intro hd
    rw [hd, zero_mul, zero_mul, add_eq_zero_iff_eq_neg] at ec
    exact hs p hp (Ideal.mul_mem_left _ _ (ec.symm ▸
      p.val.asIdeal.neg_mem (p.val.asIdeal.mul_mem_right _ hp)))

end AlgebraicGeometry.RingMilnor.Surface
