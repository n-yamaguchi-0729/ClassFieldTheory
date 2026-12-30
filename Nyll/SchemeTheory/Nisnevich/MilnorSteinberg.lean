/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorMultilinear
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Algebra.Field.Basic

/-! # Skew symmetry of Milnor symbols over a field

The two-variable argument is also used for the operators defining the
residue. Only bilinearity and the Steinberg relation are needed.
-/

public section

universe u v

namespace AlgebraicGeometry.RingMilnor

open Function

variable {F : Type u} [Field F] {A : Type v} [AddCommGroup A] {n : ℕ}

section Pairing

variable (f : Fˣ → Fˣ → A)
    (hl : ∀ a b c, f (a * b) c = f a c + f b c)
    (hr : ∀ a b c, f a (b * c) = f a b + f a c)
    (hs : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → f a b = 0)

include hl hr hs

/-- A Steinberg pairing kills a pair of opposite elements. -/
theorem neg_self_of_steinberg (a : Fˣ) : f a (-a) = 0 := by
  have h₁ (b : Fˣ) : f 1 b = 0 := by
    have he := hl 1 1 b
    rw [one_mul] at he
    exact (add_left_cancel ((add_zero _).trans he)).symm
  by_cases ha : a = 1
  · rw [ha, h₁]
  have ht : 1 - (↑a⁻¹ : F) ≠ 0 :=
    sub_ne_zero.mpr (fun h => ha (inv_eq_one.mp (Units.ext h.symm)))
  let b := Units.mk0 _ ht
  have hb : f a⁻¹ b = 0 := hs _ _ (add_sub_cancel _ _)
  have hab := hl a a⁻¹ b
  rw [mul_inv_cancel, h₁, hb, add_zero] at hab
  have he : (a : F) + ((-a * b : Fˣ) : F) = 1 := by
    rw [Units.val_mul, Units.val_neg, neg_mul]
    change (a : F) + -((a : F) * (1 - (↑a⁻¹ : F))) = 1
    rw [mul_sub, mul_one, Units.mul_inv, neg_sub, add_sub_cancel]
  have h := hs a (-a * b) he
  rwa [hr, ← hab, add_zero] at h

/-- Interchanging the inputs negates a Steinberg pairing. -/
theorem anti_of_steinberg (a b : Fˣ) : f a b = -f b a := by
  have he := neg_self_of_steinberg f hl hr hs (a * b)
  have h₁ : f a (-(a * b)) = f a b := by
    rw [← neg_mul, hr, neg_self_of_steinberg f hl hr hs, zero_add]
  have h₂ : f b (-(a * b)) = f b a := by
    rw [← mul_neg, hr, neg_self_of_steinberg f hl hr hs, add_zero]
  rw [hl, h₁, h₂] at he
  exact eq_neg_of_add_eq_zero_left he

end Pairing

variable (a : Fin n → Fˣ) (i j : Fin n) (hij : i ≠ j)

include hij in
/-- Opposite entries in any two positions kill the symbol. -/
theorem symbol_neg_self (ha : a j = -a i) : symbol a = 0 := by
  let f := fun x y => symbol (update (update a i x) j y)
  have h := neg_self_of_steinberg f (fun x y z => by
    unfold f
    rw [update_comm hij, update_comm hij, update_comm hij, symbol_mul])
    (fun x y z => symbol_mul _ _ _ _) (fun x y h => by
      apply symbol_steinberg _ i j hij
      rwa [update_self, update_of_ne hij, update_self]) (a i)
  unfold f at h
  rwa [← ha, update_eq_self, update_eq_self] at h

include hij in
/-- Swapping two distinct coordinates negates the symbol. -/
theorem symbol_swap :
    symbol (update (update a i (a j)) j (a i)) = -symbol a := by
  let f := fun x y => symbol (update (update a i x) j y)
  have h := anti_of_steinberg f (fun x y z => by
    unfold f
    rw [update_comm hij, update_comm hij, update_comm hij, symbol_mul])
    (fun x y z => symbol_mul _ _ _ _) (fun x y h => by
      apply symbol_steinberg _ i j hij
      rwa [update_self, update_of_ne hij, update_self]) (a j) (a i)
  unfold f at h
  rwa [update_eq_self, update_eq_self] at h

end AlgebraicGeometry.RingMilnor
