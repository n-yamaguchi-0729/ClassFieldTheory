/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormResidue
public import StacksFrontier.AlgebraicGeometry.Chow.TameSymbolComparison.DegreeTwo

/-!
# Orders and symbols at a singular point of a curve

When the normalization is finite, the first boundary measures lengths in
the possibly singular local ring. The second is the determinant symbol of
Stacks 02Q1, with the two inputs reversed.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor

open IsLocalRing Stacks.Chow

variable {E : Type u} [Field E]

theorem intEquiv_tensorEquiv (a : K E 0) :
    milnorKTheoryZeroAddEquiv E (tensorEquiv E 0 a) = intEquiv E a := by
  have h : tensorEquiv E 0 a = milnorKZeroMap E (intEquiv E a) := by
    apply Subtype.ext
    rw [tensorEquiv_val, toMilnorRing_zero_degree]
    change _ = (milnorKSteinbergIdeal E).ringCon.mk'
      (algebraMap ℤ (MilnorKTensorAlgebra E) (intEquiv E a))
    rw [Algebra.algebraMap_eq_smul_one, map_zsmul, map_one]
  rw [h, milnorKTheoryZeroAddEquiv_milnorKZeroMap]

theorem unitsEquiv_tensorEquiv (a : K E 1) :
    milnorKTheoryOneAddEquiv E (tensorEquiv E 1 a) = toUnits a :=
  milnorKTheoryOneAddEquiv_of_coe_eq _ (toUnits a).toMul (toMilnorRing_one_degree a)

theorem tensorEquiv_pair (a : Fin 2 → Eˣ) :
    tensorEquiv E 2 (symbol a) = milnorKTwoPureSymbol E (a 0) (a 1) := by
  apply Subtype.ext
  rw [tensorEquiv_val, toMilnorRing_symbol, coe_milnorKTwoPureSymbol_eq_mul, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_zero, milnorKSymbolProd_cons, milnorKSymbolProd_singleton]
  rfl

theorem tensorEquiv_pair_swap (a : Fin 2 → Eˣ) :
    tensorEquiv E 2 (symbol a) = -milnorKTwoPureSymbol E (a 1) (a 0) := by
  apply Subtype.ext
  rw [tensorEquiv_pair, AddSubgroup.coe_neg, coe_milnorKTwoPureSymbol_eq_mul,
    coe_milnorKTwoPureSymbol_eq_mul]
  exact eq_neg_of_add_eq_zero_left (milnorKSymbol_mul_add_mul_comm _ _)

variable (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
    (hd : ringKrullDim A = 1) [Module.Finite A ↥(integralClosure A F)]

theorem intEquiv_oneDimResidue (a : K F 1) :
    intEquiv (ResidueField A) (oneDimResidue A F hd 0 a) =
      letI := (Ring.krullDimLE_iff.2 (by rw [hd]; exact_mod_cast le_rfl) : Ring.KrullDimLE 1 A)
      ordInt A ((toUnits a).toMul : F) (toUnits a).toMul.ne_zero := by
  have h : tensorEquiv F 1 a = (milnorKTheoryOneAddEquiv F).symm (toUnits a) := by
    apply (milnorKTheoryOneAddEquiv F).injective
    rw [unitsEquiv_tensorEquiv, AddEquiv.apply_symm_apply]
  rw [← intEquiv_tensorEquiv, tensorEquiv_oneDimResidue, pow_zero, one_smul, h]
  exact oneDimTameSymbol_zero_eq_ordInt A F hd (toUnits a).toMul

theorem toUnits_oneDimResidue_symbol (a : Fin 2 → Fˣ) :
    (toUnits (oneDimResidue A F hd 1 (symbol a))).toMul =
      tameSymbol (K := F) hd (a 1) (a 0) := by
  rw [← unitsEquiv_tensorEquiv, tensorEquiv_oneDimResidue, tensorEquiv_pair_swap,
    map_neg, pow_one, neg_one_smul, neg_neg, oneDimTameSymbol_one_milnorKTwoPureSymbol,
    AddEquiv.apply_symm_apply]
  rfl

end AlgebraicGeometry.RingMilnor
