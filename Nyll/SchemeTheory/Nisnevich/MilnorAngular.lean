/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorPrepend
import Mathlib.Algebra.Ring.Parity

/-! # Orders and angular components for Milnor symbols

For a pair summing to one, one entry reduces to one, both are units,
or their poles cancel. The signed angular component is the one relative
to the opposite uniformizer. It incorporates the repeated-uniformizer
term in the tame residue.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor

/-- The order and leading coefficient identities used to construct a residue. -/
structure TameParameters (F : Type u) (k : Type v) [Field F] [Field k] where
  /-- Additive order of a nonzero element. -/
  ord : Fˣ → ℤ
  /-- Leading coefficient relative to the chosen uniformizer. -/
  ac : Fˣ →* kˣ
  /-- Orders add under multiplication. -/
  ord_mul : ∀ a b, ord (a * b) = ord a + ord b
  /-- All possible reductions of a Steinberg pair. -/
  pair : ∀ a b : Fˣ, (a : F) + (b : F) = 1 →
    (ord a = 0 ∧ ac a = 1) ∨ (ord b = 0 ∧ ac b = 1) ∨
    (ord a = 0 ∧ ord b = 0 ∧ (ac a : k) + (ac b : k) = 1) ∨
    (ord a = ord b ∧ ac b = -ac a)

namespace TameParameters

variable {F : Type u} {k : Type v} [Field F] [Field k] (p : TameParameters F k)
    {n : ℕ}

/-- The leading coefficient for the opposite choice of uniformizer. -/
def signed : Fˣ →* kˣ where
  toFun a := (-1 : kˣ) ^ p.ord a * p.ac a
  map_one' := by
    have h := p.ord_mul 1 1
    rw [one_mul] at h
    rw [show p.ord 1 = 0 from (add_left_cancel ((add_zero _).trans h)).symm,
      zpow_zero, map_one, one_mul]
  map_mul' a b := by rw [p.ord_mul, zpow_add, map_mul, mul_mul_mul_comm]

theorem signed_of_ord_eq_zero {a : Fˣ} (h : p.ord a = 0) : p.signed a = p.ac a := by
  change (-1 : kˣ) ^ p.ord a * p.ac a = _
  rw [h, zpow_zero, one_mul]

theorem signed_of_opposite {a b : Fˣ} (he : p.ord a = p.ord b)
    (h : p.ac b = -p.ac a) : p.signed b = -p.signed a := by
  change (-1 : kˣ) ^ p.ord b * p.ac b = -((-1 : kˣ) ^ p.ord a * p.ac a)
  rw [h, mul_neg, he]

variable (a b : Fˣ) (h : (a : F) + (b : F) = 1) (c : K k n)

include h

theorem ac_pair : prepend (p.ac a) (prepend (p.ac b) c) = 0 := by
  rcases p.pair a b h with ⟨_, ha⟩ | ⟨_, hb⟩ | ⟨_, _, hab⟩ | ⟨_, hb⟩
  · rw [ha, prepend_one]
  · rw [hb, prepend_one, map_zero]
  · exact prepend_steinberg _ _ hab _
  · rw [hb, prepend_neg_self]

theorem signed_pair : prepend (p.signed a) (prepend (p.signed b) c) = 0 := by
  rcases p.pair a b h with ⟨he, ha⟩ | ⟨he, hb⟩ | ⟨ha, hb, hab⟩ | ⟨he, hb⟩
  · rw [p.signed_of_ord_eq_zero he, ha, prepend_one]
  · rw [p.signed_of_ord_eq_zero he, hb, prepend_one, map_zero]
  · rw [p.signed_of_ord_eq_zero ha, p.signed_of_ord_eq_zero hb, prepend_steinberg _ _ hab]
  · rw [p.signed_of_opposite he hb, prepend_neg_self]

/-- Cancellation of the two mixed terms in the Steinberg relation. -/
theorem cross_pair :
    p.ord a • prepend (p.ac b) c = p.ord b • prepend (p.signed a) c := by
  rcases p.pair a b h with ⟨he, ha⟩ | ⟨he, hb⟩ | ⟨ha, hb, _⟩ | ⟨he, hb⟩
  · rw [p.signed_of_ord_eq_zero he, ha, prepend_one, he, zero_smul, smul_zero]
  · rw [hb, prepend_one, he, zero_smul, smul_zero]
  · rw [ha, hb, zero_smul, zero_smul]
  · rw [← he, ← prepend_zpow, ← prepend_zpow, hb]
    change prepend ((-p.ac a) ^ p.ord a) c =
      prepend (((-1 : kˣ) ^ p.ord a * p.ac a) ^ p.ord a) c
    by_cases ht : Even (p.ord a)
    · rw [ht.neg_zpow, ht.neg_one_zpow, one_mul]
    · rw [neg_one_zpow_eq_ite, ite_eq_right ht, neg_one_mul]

end TameParameters

end AlgebraicGeometry.RingMilnor
