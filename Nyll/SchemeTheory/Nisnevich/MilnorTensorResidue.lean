/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTensorNatural
public import Nyll.SchemeTheory.Nisnevich.MilnorTameResidue
public import StacksFrontier.AlgebraicGeometry.Chow.DvrTameSymbol.MilnorTameSymbol

/-!
# Comparison with the tame symbol of the graded Milnor K-ring

The symbol presentation puts the uniformizer first. In the tensor
presentation the uniformizer comes last. The comparison in target
degree `n` therefore includes the factor `(-1)^n`.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor

open Stacks.Chow IsLocalRing IsDiscreteValuationRing DVR

variable {F : Type v} [Field F] {n : ℕ}

theorem toMilnorRing_symbol_comm (a : Fˣ) (b : Fin n → Fˣ) :
    (-1 : ℤ) ^ n • (milnorKSymbol F a * toMilnorRing F n (symbol b)) =
      toMilnorRing F n (symbol b) * milnorKSymbol F a := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul, toMilnorRing_empty, mul_one, one_mul]
  | succ n ih =>
    have h := eq_neg_of_add_eq_zero_left (milnorKSymbol_mul_add_mul_comm a (b 0))
    rw [← Fin.cons_self_tail b, toMilnorRing_cons, ← mul_assoc, h, neg_mul, mul_assoc,
      pow_succ, mul_neg_one, neg_smul, smul_neg, neg_neg, ← mul_smul_comm, ih, mul_assoc]

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (F : Type v) [Field F] [Algebra R F] [IsFractionRing R F]
    {π : R} (hπ : Irreducible π)

local notation "U" => unitInField R F
local notation "r" => residueUnit R

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem toMilnorRing_unitSymbolProd (a : Fin n → Rˣ) :
    toMilnorRing F n (symbol (U ∘ a)) = unitSymbolProd F (List.ofFn a) := by
  rw [toMilnorRing_symbol, Function.comp_def, List.ofFn_comp' a (unitInField R F)]
  rfl

theorem toMilnorRing_residueSymbolProd (a : Fin n → Rˣ) :
    toMilnorRing (ResidueField R) n (symbol (r ∘ a)) = residueSymbolProd R (List.ofFn a) := by
  rw [toMilnorRing_symbol, Function.comp_def, List.ofFn_comp' a (residueUnit R)]
  rfl

theorem tensorEquiv_tameResidueAt (x : K F (n + 1)) :
    tensorEquiv (ResidueField R) n (tameResidue R F n x) =
      (-1 : ℤ) ^ n • dvrMilnorTameSymbol hπ n (tensorEquiv F (n + 1) x) := by
  have he : (tensorEquiv (ResidueField R) n).toAddMonoidHom.comp (tameResidue R F n) =
      (-1 : ℤ) ^ n • (dvrMilnorTameSymbol hπ n).comp
        (tensorEquiv F (n + 1)).toAddMonoidHom := by
    apply hom_ext_units_uniformizer F hπ
    · intro a
      rw [AddMonoidHom.comp_apply, tameResidue_units, map_zero, AddMonoidHom.smul_apply,
        AddMonoidHom.comp_apply,
        dvrMilnorTameSymbol_eq_zero_of_units (F := F) hπ n (List.ofFn a)
          (toMilnorRing_unitSymbolProd F a), smul_zero]
    · intro a
      rw [AddMonoidHom.comp_apply, prepend_symbol, tameResidue_uniformizer,
        AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, ← map_zsmul]
      apply Subtype.ext
      refine (toMilnorRing_residueSymbolProd a).trans
        (dvrMilnorTameSymbol_uniformizer (F := F) hπ n (List.ofFn a) ?_).symm
      change (-1 : ℤ) ^ n • toMilnorRing F (n + 1)
        (symbol (Fin.cons (uniformizer F hπ) (U ∘ a))) = _
      rw [toMilnorRing_cons, toMilnorRing_symbol_comm, toMilnorRing_unitSymbolProd]
      rfl
  exact DFunLike.congr_fun he x

variable (R)

theorem tensorEquiv_tameResidue (x : K F (n + 1)) :
    tensorEquiv (ResidueField R) n (tameResidue R F n x) =
      (-1 : ℤ) ^ n • dvrMilnorTameSymbol' R F n (tensorEquiv F (n + 1) x) :=
  tensorEquiv_tameResidueAt F (exists_irreducible R).choose_spec x

end AlgebraicGeometry.RingMilnor
