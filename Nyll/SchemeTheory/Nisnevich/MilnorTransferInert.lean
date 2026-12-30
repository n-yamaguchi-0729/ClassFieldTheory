/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferIntegral

/-!
# Conjugates at a valuation of full residue degree

When the residue extension has the full degree, lifting a primitive
residue class gives an integral generator. Its minimal polynomial
reduces to the minimal polynomial downstairs. The multiset formula
then computes the residue norm, including inseparable residue fields.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open IsDiscreteValuationRing IsLocalRing DVR Module Stacks.Chow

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

open Polynomial IntermediateField

variable (c : PowerBasis (ResidueField R) (ResidueField S))
    (hf : finrank (ResidueField R) (ResidueField S) = finrank F E)

include hf

omit [IsFractionRing S E] in
theorem minpoly_of_residue_generator {a : S} (ha : residue S a = c.gen) :
    (minpoly R a).map (residue R) = minpoly k c.gen := by
  have hi := Algebra.IsIntegral.isIntegral (R := R) a
  have hc : (algebraMap k l).comp (residue R) = (residue S).comp (algebraMap R S) :=
    RingHom.ext fun _ => rfl
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic c.isIntegral_gen)
    ((minpoly.monic hi).map _) (minpoly.dvd _ _ ?_) ?_
  · rw [← ha, ← map_aeval_eq_aeval_map hc, minpoly.aeval, map_zero]
  · rw [(minpoly.monic hi).natDegree_map, c.natDegree_minpoly, ← c.finrank, hf]
    have h := minpoly.isIntegrallyClosed_eq_field_fractions F E hi
    have hl := congrArg natDegree h
    rw [(minpoly.monic hi).natDegree_map] at hl
    rw [← hl]
    exact Nat.le_of_dvd finrank_pos
      (minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := F) (η a)))

omit [IsFractionRing S E] in
theorem exists_integral_basis :
    ∃ (a : S) (b : PowerBasis F E), residue S a = c.gen ∧ b.gen = η a := by
  obtain ⟨a, ha⟩ := residue_surjective c.gen
  have hi := Algebra.IsIntegral.isIntegral (R := F) (η a)
  have hj := Algebra.IsIntegral.isIntegral (R := R) a
  have ht : F⟮η a⟯ = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_le le_top
    rw [finrank_top', adjoin.finrank hi,
      minpoly.isIntegrallyClosed_eq_field_fractions F E hj, (minpoly.monic hj).natDegree_map,
      ← (minpoly.monic hj).natDegree_map (residue R), minpoly_of_residue_generator R S c hf ha,
      c.natDegree_minpoly, ← c.finrank, hf]
  exact ⟨a, PowerBasis.ofAdjoinSimpleEqTop hi ht, ha, PowerBasis.ofAdjoinSimpleEqTop_gen hi ht⟩

variable [hN : Normal F E] (b : PowerBasis F E) (hp : (finrank F E).Prime)

include hp in
theorem inert_residue_conjugates (x : MilnorKRing l) :
    genMultiplicity b • ∑ σ : E →ₐ[F] E,
      milnorKRingMap (residueConjugate R S σ).toRingHom x =
      milnorKRingMap (algebraMap k l) (milnorKNormRing k l x) := by
  have hp' : (finrank k l).Prime := hf.symm ▸ hp
  obtain ⟨d, hd⟩ := exists_transfer_of_prime hp'
  obtain ⟨a, b', ha, hb⟩ := exists_integral_basis R S d hf
  have he := residue_minpoly_eq_prod R S b' hb
  rw [minpoly_of_residue_generator R S d hf ha, ha] at he
  rw [hd, transfer_of_conjugates d (residueConjugate R S (F := F) (E := E) ·) _ he,
    genMultiplicity_eq b b' (hN.splits _) (hN.splits _)]

end AlgebraicGeometry.RingMilnor.BassTate
