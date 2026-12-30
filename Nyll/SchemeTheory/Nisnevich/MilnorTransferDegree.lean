/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferInert
public import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# The local degree formula and the sum of residue conjugates

A finite local extension of discrete valuation rings has degree
equal to the product of its ramification index and residue degree.
For a normal extension of prime degree this gives two cases. The
sum of the induced conjugates counts the residue transfer exactly
as many times as the ramification index.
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

theorem local_degree (F E : Type u) [Field F] [Field E] [Algebra R F] [Algebra S E]
    [IsFractionRing R F] [IsFractionRing S E] [Algebra F E]
    [Algebra R E] [IsScalarTower R F E] [IsScalarTower R S E] :
    e * finrank k l = finrank F E := by
  have := FaithfulSMul.of_field_isFractionRing R S F E
  have hs := IsLocalRing.primesOver_eq S (IsDiscreteValuationRing.not_a_field R)
  have he (q : (maximalIdeal R).primesOver S) : q.val = maximalIdeal S :=
    Set.mem_singleton_iff.mp (hs ▸ q.property)
  let : Unique ((maximalIdeal R).primesOver S) :=
    ⟨⟨⟨maximalIdeal S, hs ▸ Set.mem_singleton _⟩⟩, fun q => Subtype.ext (he q)⟩
  have ht := Ideal.sum_ramification_inertia_eq_finrank (maximalIdeal R) S
  rw [Fintype.sum_unique, he, Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal R)] at ht
  rw [IsFractionRing.finrank_eq R F S E]
  exact ht

variable [hN : Normal F E] (b : PowerBasis F E)

theorem ramified_residue_conjugates (hf : finrank k l = 1) (x : MilnorKRing l) :
    genMultiplicity b • ∑ σ : E →ₐ[F] E,
      milnorKRingMap (residueConjugate R S σ).toRingHom x =
      finrank F E • milnorKRingMap (algebraMap k l) (milnorKNormRing k l x) := by
  have hb := (Algebra.finrank_eq_one_iff_bijective_algebraMap).mp hf
  have he (σ : E →ₐ[F] E) : (residueConjugate R S σ).toRingHom = RingHom.id l := by
    apply RingHom.ext
    intro y
    obtain ⟨z, rfl⟩ := hb.2 y
    exact (residueConjugate R S σ).commutes z
  have hi : (algebraMap k l).comp
      ((RingEquiv.ofBijective (algebraMap k l) hb).symm : l →+* k) = RingHom.id l :=
    RingHom.ext (RingEquiv.ofBijective (algebraMap k l) hb).apply_symm_apply
  simp only [he, milnorKRingMap_id_apply, Finset.sum_const, Finset.card_univ]
  rw [← mul_smul, genMultiplicity_mul_card b (hN.splits _),
    milnorKNormRing_of_bijective hb, milnorKRingMap_comp_apply, hi, milnorKRingMap_id_apply]

theorem residue_conjugates (hp : (finrank F E).Prime) (x : MilnorKRing l) :
    genMultiplicity b • ∑ σ : E →ₐ[F] E,
      milnorKRingMap (residueConjugate R S σ).toRingHom x =
      e • milnorKRingMap (algebraMap k l) (milnorKNormRing k l x) := by
  have he := local_degree R S F E
  rcases hp.eq_one_or_self_of_dvd _ (dvd_of_mul_left_eq _ he) with hf | hf
  · rw [ramified_residue_conjugates R S b hf]
    rw [hf, mul_one] at he
    rw [he]
  · have he' : e = 1 := by
      rw [hf] at he
      exact Nat.eq_of_mul_eq_mul_right hp.pos (he.trans (one_mul _).symm)
    rw [he', one_smul]
    exact inert_residue_conjugates R S hf b hp x

end AlgebraicGeometry.RingMilnor.BassTate
