/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePair

/-! # Steinberg pairs of rational functions on a surface -/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor.Surface

variable {F : Type u} [Field F]

/-- The Milnor symbol of two nonzero rational functions. -/
def fieldPair (a b : Fˣ) : K F 2 :=
  prepend a (prepend b (symbol (fun _ : Fin 0 => 1)))

theorem fieldPair_prepend (a b : Fˣ) :
    fieldPair a b = prepend a (symbol (fun _ : Fin 1 => b)) := by
  have h : Fin.cons b (fun _ : Fin 0 => (1 : Fˣ)) = fun _ => b := by
    funext i
    fin_cases i
    rfl
  rw [fieldPair, prepend_symbol, h]

theorem fieldPair_eq (a b : Fˣ) : fieldPair a b = symbol ![a, b] := by
  rw [fieldPair_prepend, prepend_symbol]
  apply congrArg symbol
  funext i
  fin_cases i <;> rfl

theorem fieldPair_swap (a b : Fˣ) : fieldPair a b = -fieldPair b a :=
  prepend_anti a b _

theorem fieldPair_mul_left (a b c : Fˣ) : fieldPair (a * b) c = fieldPair a c + fieldPair b c :=
  prepend_mul a b _

theorem fieldPair_mul_right (a b c : Fˣ) : fieldPair a (b * c) = fieldPair a b + fieldPair a c := by
  rw [fieldPair_swap, fieldPair_mul_left, neg_add, fieldPair_swap b, fieldPair_swap c,
    neg_neg, neg_neg]

@[simp]
theorem fieldPair_one_left (a : Fˣ) : fieldPair 1 a = 0 := prepend_one _

@[simp]
theorem fieldPair_one_right (a : Fˣ) : fieldPair a 1 = 0 := by
  rw [fieldPair_swap, fieldPair_one_left, neg_zero]

theorem fieldPair_div_left (a b c : Fˣ) : fieldPair (a / b) c = fieldPair a c - fieldPair b c := by
  apply eq_sub_iff_add_eq.mpr
  rw [← fieldPair_mul_left, div_mul_cancel]

theorem fieldPair_div_right (a b c : Fˣ) : fieldPair a (b / c) = fieldPair a b - fieldPair a c := by
  apply eq_sub_iff_add_eq.mpr
  rw [← fieldPair_mul_right, div_mul_cancel]

theorem fieldPair_zpow_left (a b : Fˣ) (n : ℤ) :
    fieldPair (a ^ n) b = n • fieldPair a b :=
  prepend_zpow a n _

theorem fieldPair_zpow_right (a b : Fˣ) (n : ℤ) :
    fieldPair a (b ^ n) = n • fieldPair a b := by
  rw [fieldPair_swap, fieldPair_zpow_left, fieldPair_swap b, smul_neg, neg_neg]

theorem fieldPair_steinberg (a b : Fˣ) (h : (a : F) + b = 1) : fieldPair a b = 0 :=
  prepend_steinberg a b h _

theorem fieldPair_neg_self (a : Fˣ) : fieldPair a (-a) = 0 := prepend_neg_self a _

theorem fieldPair_self (a : Fˣ) : fieldPair a a = -fieldPair a (-1) := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← fieldPair_mul_right, mul_neg_one, fieldPair_neg_self]

end AlgebraicGeometry.RingMilnor.Surface
