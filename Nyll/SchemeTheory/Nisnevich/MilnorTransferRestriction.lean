/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferDegree
public import Nyll.SchemeTheory.Nisnevich.MilnorTransferResidueLinear

/-!
# Restricting the norm–residue comparison back to the extension

For a normal extension of prime degree the discrepancy is killed by
the degree. Indeed the two composites agree after restriction and
multiplication by the ramification index, by the conjugate formulas
and functoriality of the tame residue.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open IsLocalRing DVR Module Stacks.Chow

variable (R S : Type u) {F E : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field F] [Field E] [Algebra R F] [Algebra S E] [IsFractionRing R F] [IsFractionRing S E]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra F E] [FiniteDimensional F E]
    [Algebra R E] [IsScalarTower R F E] [IsScalarTower R S E] [Module.Finite R S]

local notation "k" => ResidueField R
local notation "l" => ResidueField S
local notation "ι" => algebraMap F E
local notation "η" => algebraMap S E

local notation "e" => Ideal.ramificationIdx (maximalIdeal S) R
local notation "δ" => residueError R S F E

variable [hN : Normal F E] (b : PowerBasis F E) (hp : (finrank F E).Prime) {n : ℕ}

include hp

theorem map_fieldNorm_conjugates (x : K E n) :
    map (ι) n (fieldNorm F E n x) =
      genMultiplicity b • ∑ σ : E →ₐ[F] E, map σ.toRingHom n x := by
  apply toMilnorRing_injective
  rw [toMilnorRing_map, toMilnorRing_fieldNorm, milnorKNormRing_eq_transfer b hp,
    transfer_splitting b (hN.splits _), map_nsmul, map_sum]
  exact congrArg (genMultiplicity b • ·) (Finset.sum_congr rfl fun σ _ =>
    (toMilnorRing_map σ.toRingHom x).symm)

theorem map_fieldNorm_residue_conjugates (x : K l n) :
    genMultiplicity b • ∑ σ : E →ₐ[F] E,
      map (residueConjugate R S σ).toRingHom n x =
      e • map (algebraMap k l) n (fieldNorm k l n x) := by
  apply toMilnorRing_injective
  simp only [map_nsmul, map_sum, toMilnorRing_map, toMilnorRing_fieldNorm]
  exact residue_conjugates R S b hp _

theorem ramification_map_residueError (x : K E (n + 1)) :
    e • map (algebraMap k l) n (δ n x) = 0 := by
  obtain ⟨d, _⟩ := exists_transfer_of_prime hp
  have hc (r : R) : ι (algebraMap R F r) = η (algebraMap R S r) := by
    rw [← IsScalarTower.algebraMap_apply R F E, ← IsScalarTower.algebraMap_apply R S E]
  have he : tameResidue S E n
      (map (ι) (n + 1) (fieldNorm F E (n + 1) x)) =
      e • map (algebraMap k l) n (tameResidue R F n (fieldNorm F E (n + 1) x)) :=
    DFunLike.congr_fun (tameResidue_naturality (ι) hc n) _
  rw [residueError, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    map_sub, smul_sub, ← he, map_fieldNorm_conjugates d hp, map_nsmul, map_sum,
    ← map_fieldNorm_residue_conjugates R S d hp, sub_eq_zero]
  exact congrArg (genMultiplicity d • ·) (Finset.sum_congr rfl fun σ _ =>
    tameResidue_conjugate R S σ x)

theorem smul_residueError (x : K E (n + 1)) :
    finrank F E • δ n x = 0 := by
  have h := congrArg (fieldNorm k l n) (ramification_map_residueError R S hp x)
  rw [map_nsmul, fieldNorm_map, natCast_zsmul, map_zero, ← mul_smul, local_degree R S F E] at h
  exact h

theorem residueError_zero (x : K E 1) : δ 0 x = 0 := by
  have h := congrArg (intEquiv k) (smul_residueError R S hp x)
  rw [map_nsmul, nsmul_eq_mul, map_zero] at h
  apply (intEquiv k).injective
  rw [map_zero]
  exact (mul_eq_zero.mp h).resolve_left (Int.natCast_ne_zero.mpr hp.ne_zero)

end AlgebraicGeometry.RingMilnor.BassTate
