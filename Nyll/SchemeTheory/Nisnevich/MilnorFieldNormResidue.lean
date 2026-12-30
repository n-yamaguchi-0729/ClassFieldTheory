/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNorm
public import Nyll.SchemeTheory.Nisnevich.MilnorTensorResidue
public import StacksFrontier.AlgebraicGeometry.Chow.TameSymbolGeneral.MilnorNorm

/-!
# Residue at a possibly singular point of a curve

Sum the tame residues over the points of the normalization, taking the
field norm back to the original residue field on each summand. This
agrees with the Stacks construction after changing the sign convention.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor

open IsLocalRing IsDiscreteValuationRing Stacks.Chow Stacks.Normalization

attribute [local instance] SemilocalDvrFamily.finite_index SemilocalDvrFamily.commRing
  SemilocalDvrFamily.isDomain SemilocalDvrFamily.isDiscreteValuationRing
  SemilocalDvrFamily.algebraBase SemilocalDvrFamily.isLocalHom
  SemilocalDvrFamily.algebraFractionField SemilocalDvrFamily.isScalarTower
  SemilocalDvrFamily.isFractionRing SemilocalDvrFamily.moduleFiniteResidueField

variable (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
    (hd : ringKrullDim A = 1) {n : ℕ}

local notation "N" => normalizationDvrFamily A F hd
local notation "k" => ResidueField A

/-- Contribution of a point of the normalization, transferred to the
residue field at the original point. -/
def oneDimResidueAt (m : (N).Index) (n : ℕ) : K F (n + 1) →+ K k n :=
  (fieldNorm k (ResidueField ((N).Dvr m)) n).comp (tameResidue ((N).Dvr m) F n)

/-- The residue on a one-dimensional Noetherian local domain, with
uniformizers in the first position. -/
def oneDimResidue (n : ℕ) : K F (n + 1) →+ K k n :=
  letI := Fintype.ofFinite (N).Index
  ∑ m, oneDimResidueAt A F hd m n

theorem oneDimResidue_apply (a : K F (n + 1)) :
    oneDimResidue A F hd n a =
      letI := Fintype.ofFinite (N).Index
      ∑ m, fieldNorm k (ResidueField ((N).Dvr m)) n (tameResidue ((N).Dvr m) F n a) := by
  rw [oneDimResidue, AddMonoidHom.finsetSum_apply]
  rfl

theorem toMilnorRing_oneDimResidueAt (m : (N).Index) (a : K F (n + 1)) :
    toMilnorRing k n (oneDimResidueAt A F hd m n a) =
      (-1 : ℤ) ^ n • (N).tameShiftAt milnorKNormFamily m (toMilnorRing F (n + 1) a) := by
  rw [oneDimResidueAt, AddMonoidHom.comp_apply, toMilnorRing_fieldNorm,
    ← tensorEquiv_val, tensorEquiv_tameResidue, AddSubgroup.coe_zsmul, map_zsmul]
  rfl

theorem tensorEquiv_oneDimResidue (a : K F (n + 1)) :
    tensorEquiv k n (oneDimResidue A F hd n a) =
      (-1 : ℤ) ^ n • oneDimTameSymbol A F hd n (tensorEquiv F (n + 1) a) := by
  apply Subtype.ext
  rw [tensorEquiv_val, oneDimResidue, AddMonoidHom.finsetSum_apply, map_sum,
    AddSubgroup.coe_zsmul, oneDimTameSymbol, SemilocalDvrFamily.coe_tameSymbol,
    SemilocalDvrFamily.tameShift_apply, Finset.smul_sum, tensorEquiv_val]
  exact Finset.sum_congr rfl fun m _ => toMilnorRing_oneDimResidueAt A F hd m a

section DVR

variable {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    (E : Type u) [Field E] [Algebra B E] [IsFractionRing B E]

theorem oneDimResidue_eq_tameResidue (n : ℕ) :
    oneDimResidue B E (ringKrullDim_eq_one B) n = tameResidue B E n := by
  apply AddMonoidHom.ext
  intro a
  apply (tensorEquiv _ _).injective
  rw [tensorEquiv_oneDimResidue, oneDimTameSymbol_eq_dvrMilnorTameSymbol',
    tensorEquiv_tameResidue]

end DVR

end AlgebraicGeometry.RingMilnor
