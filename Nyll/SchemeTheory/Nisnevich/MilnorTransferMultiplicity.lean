/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferEmbeddings

/-!
# Multiplicity and the degree bound for a discrepancy of transfers

The image of degree zero determines the common multiplicity of the
embeddings. In a normal extension two primitive-element transfers
therefore agree after restriction back to the extension, and their
difference is killed by the degree.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Stacks.Chow Stacks.Chow.MonicIrreducibleOfDegree

open Polynomial

variable {F E : Type u} [Field F] [Field E] [Algebra F E] (b : PowerBasis F E)

variable {H : Type u} [Field H] [Algebra F H]

theorem nsmul_one_injective (L : Type u) [Field L] :
    Function.Injective (fun n : ℕ => n • (1 : MilnorKRing L)) := by
  intro n m h
  apply Nat.cast_injective (R := ℤ)
  apply (intEquiv L).symm.injective
  apply toMilnorRing_injective
  rw [toMilnorRing_zero_degree, toMilnorRing_zero_degree, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply, natCast_zsmul, natCast_zsmul]
  exact h

variable [FiniteDimensional F E]

theorem genMultiplicity_mul_card (hs : ((minpoly F b.gen).map (algebraMap F H)).Splits) :
    genMultiplicity b * Fintype.card (E →ₐ[F] H) = Module.finrank F E := by
  have he := transfer_splitting b hs 1
  rw [(isMilnorNorm_transfer b).map_one, natCast_zsmul, map_nsmul, map_one] at he
  simp only [map_one, Finset.sum_const, Finset.card_univ] at he
  apply nsmul_one_injective H
  dsimp only
  rw [mul_smul]
  exact he.symm

variable (c : PowerBasis F E)

theorem genMultiplicity_eq (hs : ((minpoly F b.gen).map (algebraMap F H)).Splits)
    (ht : ((minpoly F c.gen).map (algebraMap F H)).Splits) :
    genMultiplicity b = genMultiplicity c := by
  have hb := genMultiplicity_mul_card b hs
  have hc := genMultiplicity_mul_card c ht
  have hpos : 0 < Module.finrank F E := Module.finrank_pos
  rw [← hb] at hpos
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left hpos) (hb.trans hc.symm)

theorem map_transfer_eq (hs : ((minpoly F b.gen).map (algebraMap F H)).Splits)
    (ht : ((minpoly F c.gen).map (algebraMap F H)).Splits) (x : MilnorKRing E) :
    milnorKRingMap (algebraMap F H) (transfer b x) =
      milnorKRingMap (algebraMap F H) (transfer c x) := by
  rw [transfer_splitting b hs, transfer_splitting c ht, genMultiplicity_eq b c hs ht]

theorem smul_transfer_eq_of_split [FiniteDimensional F H]
    (hs : ((minpoly F b.gen).map (algebraMap F H)).Splits)
    (ht : ((minpoly F c.gen).map (algebraMap F H)).Splits) (x : MilnorKRing E) :
    Module.finrank F H • transfer b x = Module.finrank F H • transfer c x := by
  have he := congrArg (milnorKNormRing F H) (map_transfer_eq b c hs ht x)
  rw [milnorKNormRing_milnorKRingMap, milnorKNormRing_milnorKRingMap,
    natCast_zsmul, natCast_zsmul] at he
  exact he

theorem smul_transfer_eq [h : Normal F E] (x : MilnorKRing E) :
    Module.finrank F E • transfer b x = Module.finrank F E • transfer c x :=
  smul_transfer_eq_of_split b c (h.splits _) (h.splits _) x

end AlgebraicGeometry.RingMilnor.BassTate
