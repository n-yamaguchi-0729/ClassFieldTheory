/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSymbols

/-! # Multilinearity of a Milnor symbol in a fixed argument -/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function

variable {R : Type u} [CommRing R] {n : ℕ} (a : Fin n → Rˣ) (i : Fin n)

theorem symbol_one : symbol (update a i 1) = 0 := by
  have h := symbol_mul a i 1 1
  rw [one_mul] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

theorem symbol_eq_zero_of_eq_one (h : a i = 1) : symbol a = 0 := by
  have he := symbol_one a i
  rwa [← h, update_eq_self] at he

/-- Vary one coordinate, keeping the others fixed. -/
def symbolArgument : Additive Rˣ →+ K R n where
  toFun x := symbol (update a i x.toMul)
  map_zero' := symbol_one a i
  map_add' x y := symbol_mul a i x.toMul y.toMul

theorem symbol_inv (x : Rˣ) :
    symbol (update a i x⁻¹) = -symbol (update a i x) :=
  map_neg (symbolArgument a i) (Additive.ofMul x)

theorem symbol_zpow (x : Rˣ) (m : ℤ) :
    symbol (update a i (x ^ m)) = m • symbol (update a i x) :=
  map_zsmul (symbolArgument a i) m (Additive.ofMul x)

end AlgebraicGeometry.RingMilnor
