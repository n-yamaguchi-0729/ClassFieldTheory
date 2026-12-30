/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceFieldPair

/-! # Moving a pair by the difference of two Steinberg relations

Starting with two fractions whose numerators and denominators differ by
the same element, shift both by a common rational function. The resulting
formula allows the supports of the two entries to be separated. -/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.Surface

variable {F : Type u} [Field F]

theorem fieldPair_sum (a b c : Fˣ) (h : (a : F) + b = c) :
    fieldPair a b = fieldPair a c + fieldPair c b + fieldPair (-1) c := by
  have hs : ((-a / b : Fˣ) : F) + ((c / b : Fˣ) : F) = 1 := by
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, Units.val_neg, ← add_div, ← h,
      neg_add_cancel_left, div_self b.ne_zero]
  have e := fieldPair_steinberg _ _ hs
  rw [fieldPair_div_left, fieldPair_div_right, fieldPair_div_right,
    show -a = (-1 : Fˣ) * a by rw [neg_one_mul],
    fieldPair_mul_left, fieldPair_mul_left, fieldPair_self, fieldPair_swap b c,
    fieldPair_swap b (-1)] at e
  exact sub_eq_zero.mp (by
    calc
      fieldPair a b - (fieldPair a c + fieldPair c b + fieldPair (-1) c) =
          -((fieldPair (-1) c + fieldPair a c - (fieldPair (-1) b + fieldPair a b)) -
            (-fieldPair c b - - -fieldPair (-1) b)) := by abel
      _ = 0 := by rw [e, neg_zero])

/-- For `d = a + r` and `w d = u a + r`, move the pair `{u,r}` to
pairs with `w` and a pair with the new numerator `w d`. -/
theorem fieldPair_shift (u w a r d : Fˣ)
    (ha : (a : F) + r = d) (hu : (u : F) * a + r = (w : F) * d) :
    fieldPair u r =
      fieldPair u (w * d) - fieldPair w a + fieldPair w r - fieldPair w (-1) := by
  have h := fieldPair_sum (u * a) r (w * d) hu
  rw [fieldPair_mul_left, fieldPair_mul_left, fieldPair_mul_left w, fieldPair_mul_right a,
    fieldPair_mul_right (-1), fieldPair_sum a r d ha, fieldPair_swap a w, fieldPair_swap (-1) w]
    at h
  rw [eq_sub_iff_add_eq]
  apply add_right_cancel (b := fieldPair a d + fieldPair d r + fieldPair (-1) d)
  calc
    _ = fieldPair u r + (fieldPair a d + fieldPair d r + fieldPair (-1) d) +
        fieldPair w (-1) := by abel
    _ = _ := by rw [h]; abel

variable {A : Type v} [AddCommGroup A] (φ : K F 2 →+ A)

theorem fieldPair_shift_vanish (u w a r d : Fˣ) (ha : (a : F) + r = d)
    (hu : (u : F) * a + r = (w : F) * d)
    (h₁ : φ (fieldPair u (w * d)) = 0) (h₂ : φ (fieldPair w a) = 0)
    (h₃ : φ (fieldPair w r) = 0) (h₄ : φ (fieldPair w (-1)) = 0) :
    φ (fieldPair u r) = 0 := by
  rw [fieldPair_shift u w a r d ha hu, map_sub, map_add, map_sub, h₁, h₂, h₃, h₄,
    sub_zero, add_zero, sub_zero]

end AlgebraicGeometry.RingMilnor.Surface
