/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.RegularSectionChain
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! # Regular curve equations on a regular surface section -/

@[expose] public section

universe u

open IsLocalRing

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] {n : ℕ} {I J P Q : Ideal R}

/-- A regular section remains regular as a closed subscheme of any
intermediate quotient. -/
theorem RegularSection.quotient (h : RegularSection P n) (i : I ≤ P) :
    RegularSection (P.map (Ideal.Quotient.mk I)) n := by
  let e := DoubleQuot.quotQuotEquivQuotOfLE i
  have := h.1
  exact ⟨IsRegularLocalRing.of_ringEquiv e.symm, (ringKrullDim_eq_of_ringEquiv e).trans h.2⟩

/-- A containment of regular sections of equal dimension is equality. -/
theorem RegularSection.eq_of_le (h : RegularSection I n) (h' : RegularSection J n)
    (i : I ≤ J) : I = J := by
  have := h.1
  have : IsDomain (R ⧸ I) := isDomain _
  refine i.antisymm fun x hx => ?_
  by_contra hn
  have hr : Ideal.Quotient.mk I x ≠ 0 := Ideal.Quotient.eq_zero_iff_mem.not.mpr hn
  have he : Ideal.Quotient.factor i (Ideal.Quotient.mk I x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hd := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor i)
    (Ideal.Quotient.factor_surjective i) (mem_nonZeroDivisors_of_ne_zero hr) he
  rw [h.2, h'.2] at hd
  exact Nat.not_succ_le_self n (by exact_mod_cast hd)

/-- In dimension two a regular curve has a single local equation which
can be completed to a regular system of parameters. -/
theorem RegularSection.curve_equation [IsRegularLocalRing R] (h : RegularSection P 1)
    (hd : ringKrullDim R = 2) : ∃ t : R, Ideal.span {t} = P := by
  have ha : RegularSection (⊥ : Ideal R) (1 + 1) :=
    regularSection_bot (by rw [Nat.cast_add, Nat.cast_one, one_add_one_eq_two, hd])
  obtain ⟨t, ht, ht'⟩ := ha.exists_curve_direction (by decide) h
  have hb := ha.cut (h.le_maximalIdeal ht) ht'
  rw [bot_sup_eq] at hb
  exact ⟨t, hb.eq_of_le h ((Ideal.span_singleton_le_iff_mem _).mpr ht)⟩

end IsRegularLocalRing
