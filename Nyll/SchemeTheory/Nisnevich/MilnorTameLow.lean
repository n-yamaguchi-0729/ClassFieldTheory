/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTameResidue
public import Nyll.SchemeTheory.Nisnevich.MilnorZero
public import Nyll.SchemeTheory.Nisnevich.MilnorUnits

/-! # The order and the two-entry tame symbol

The sign convention here uses a uniformizer in the first position.
For two fractions, the angular components cancel the powers of the
uniformizer before reducing the resulting unit.
-/

public section

universe u v

namespace AlgebraicGeometry.RingMilnor

open IsDiscreteValuationRing IsLocalRing DVR

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    {π : R} (hπ : Irreducible π)

local notation "k" => ResidueField R
local notation "v" => ord F hπ
local notation "c" => angular F hπ

/-- The residue of a single entry is its order times the empty symbol. -/
theorem tameResidue_single (a : Fin 1 → Fˣ) :
    tameResidue R F 0 (symbol a) = v (a 0) • symbol (fun _ => (1 : (k)ˣ)) := by
  rw [tameResidue_eq F hπ, tameResidueAt, TameParameters.residue_symbol]
  have he : (parameters F hπ).ac ∘ Fin.tail a = fun _ => (1 : (k)ˣ) :=
    funext fun i => Fin.elim0 i
  rw [he, TameParameters.raise, AddMonoidHom.zero_apply, sub_zero]
  rfl

/-- Under the identifications in degrees one and zero, the residue is
the normalized order of a nonzero fraction. -/
theorem intEquiv_tameResidue (x : K F 1) :
    intEquiv k (tameResidue R F 0 x) = v (unitsEquiv F x).toMul := by
  obtain ⟨a, rfl⟩ := (unitsEquiv F).symm.surjective x
  change intEquiv k (tameResidue R F 0 (symbol (fun _ => a.toMul))) =
    v ((unitsEquiv F) ((unitsEquiv F).symm a)).toMul
  rw [AddEquiv.apply_symm_apply, tameResidue_single F hπ,
    map_zsmul, intEquiv_symbol, zsmul_eq_mul, Int.cast_id, mul_one]

/-- The two-entry residue in the group of nonzero residue classes. -/
theorem tameResidue_pair (x y : Fˣ) :
    (unitsEquiv k (tameResidue R F 1 (symbol (Fin.cons x (fun _ => y))))).toMul =
      ((-1 : (k)ˣ) ^ (v x * v y) * c y ^ v x) / c x ^ v y := by
  let a : Fin 1 → Fˣ := fun _ => y
  have he : tameResidue R F 1 (symbol (Fin.cons x a)) =
      v x • symbol (c ∘ a) - v y • symbol (Fin.cons ((parameters F hπ).signed x)
        (fun _ : Fin 0 => (1 : (k)ˣ))) := by
    have hh := (parameters F hπ).residue_cons x a
    change tameResidueAt F hπ 1 (symbol (Fin.cons x a)) =
      v x • symbol (c ∘ a) - prepend _ (tameResidueAt F hπ 0 (symbol a)) at hh
    rw [← tameResidue_eq, ← tameResidue_eq, tameResidue_single F hπ,
      map_zsmul, prepend_symbol] at hh
    exact hh
  have hi : (-1 : (k)ˣ)⁻¹ = -1 := by
    apply inv_eq_of_mul_eq_one_left
    rw [neg_mul_neg, mul_one]
  change (toUnits (tameResidue R F 1 (symbol (Fin.cons x a)))).toMul = _
  rw [he, map_sub, map_zsmul, map_zsmul, toUnits_symbol, toUnits_symbol, Fin.cons_zero]
  change c y ^ v x / ((-1 : (k)ˣ) ^ v x * c x) ^ v y = _
  rw [mul_zpow, ← zpow_mul, div_mul_eq_div_div]
  congr 1
  rw [div_eq_mul_inv, ← inv_zpow, hi, mul_comm]

end AlgebraicGeometry.RingMilnor
