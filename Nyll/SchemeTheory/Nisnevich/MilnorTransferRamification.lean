/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferProjection
public import Nyll.SchemeTheory.Nisnevich.MilnorTameNaturality
public import Nyll.SchemeTheory.Nisnevich.MilnorTensorResidue

/-!
# Ramification for residues on the full Milnor ring

The residue after extension of scalars is the restriction of the residue
multiplied by the ramification index. We allow independent choices of
uniformizer on either side.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Stacks.Chow IsLocalRing

variable {R S : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    (F E : Type v) [Field F] [Field E] [Algebra R F] [Algebra S E]
    [IsFractionRing R F] [IsFractionRing S E]
    {π : R} (hπ : Irreducible π) {ρ : S} (hρ : Irreducible ρ)

/-- The coefficient of the last uniformizer in the Stacks presentation. -/
def gradedResidue : MilnorKRing F →+ MilnorKRing (ResidueField R) :=
  (MilnorKShift.shiftHom (ResidueField R)).comp
    (dvrMilnorShiftMap (F := F) hπ).toAddMonoidHom

theorem gradedResidue_one : gradedResidue F hπ 1 = 0 := by
  change MilnorKShift.shift (dvrMilnorShiftMap (F := F) hπ 1) = 0
  rw [map_one, MilnorKShift.shift_one]

theorem gradedResidue_toMilnorRing {n : ℕ} (x : K F (n + 1)) :
    gradedResidue F hπ (toMilnorRing F (n + 1) x) =
      (-1 : ℤ) ^ n • toMilnorRing (ResidueField R) n (tameResidue R F n x) := by
  have h : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [← tensorEquiv_val (tameResidue R F n x), tensorEquiv_tameResidueAt F hπ,
    AddSubgroup.coe_zsmul, smul_smul, h, one_smul]
  rfl

variable {F E}
    (f : R →+* S) [IsLocalHom f] (g : F →+* E)
    (hc : ∀ a, g (algebraMap R F a) = algebraMap S E (f a))

include hc in
theorem gradedResidue_map {e : ℕ}
    (he : (maximalIdeal R).map f = maximalIdeal S ^ e) (x : MilnorKRing F) :
    gradedResidue E hρ (milnorKRingMap g x) =
      e • milnorKRingMap (ResidueField.map f) (gradedResidue F hπ x) := by
  have h : (gradedResidue E hρ).comp (milnorKRingMap g).toAddMonoidHom =
      e • (milnorKRingMap (ResidueField.map f)).toAddMonoidHom.comp (gradedResidue F hπ) := by
    apply ring_ext
    intro n y
    change gradedResidue E hρ (milnorKRingMap g (toMilnorRing F n y)) =
      e • milnorKRingMap (ResidueField.map f) (gradedResidue F hπ (toMilnorRing F n y))
    cases n with
    | zero =>
      rw [toMilnorRing_zero_degree, map_zsmul, map_one, map_zsmul, map_zsmul,
        gradedResidue_one, gradedResidue_one, smul_zero, smul_zero, map_zero, smul_zero]
    | succ n =>
      have h' : tameResidue S E n (map g (n + 1) y) =
          e • map (ResidueField.map f) n (tameResidue R F n y) :=
        DFunLike.congr_fun (tameResidue_naturality_of_map_eq_pow f g hc he n) y
      rw [← toMilnorRing_map, gradedResidue_toMilnorRing, gradedResidue_toMilnorRing, h',
        map_nsmul, toMilnorRing_map, map_zsmul, smul_comm]
  exact DFunLike.congr_fun h x

end AlgebraicGeometry.RingMilnor.BassTate
