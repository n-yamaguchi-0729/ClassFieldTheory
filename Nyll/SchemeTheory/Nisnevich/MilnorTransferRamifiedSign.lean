/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferRamifiedRoot
import Nyll.ValuedFieldTheory.Valuation.LocalRingEquiv

/-!
# The sign of the norm of a ramified uniformizer

Write the base uniformizer as a unit times a power of the upper one
and the norm of the upper uniformizer as a unit times the lower one.
Reduction of the minimal polynomial relates these two unit factors,
including the sign in residue characteristic two.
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

open Polynomial IntermediateField

variable [hN : Normal F E] (hp : (finrank F E).Prime)
    (hf : finrank (ResidueField R) (ResidueField S) = 1)
    {π : R} (hπ : Irreducible π) {ρ : S} (hρ : Irreducible ρ)

local notation "P" => uniformizer F hπ
local notation "Q" => uniformizer E hρ
local notation "N" => Units.map (Algebra.norm F : E →* F)

local notation "j" => Units.map (RingHom.toMonoidHom (algebraMap F E))
local notation "i" => Units.map (RingHom.toMonoidHom
  (algebraMap (ResidueField R) (ResidueField S)))

include hp hf

theorem uniformizer_units :
    ∃ (u : Sˣ) (v : Rˣ),
      j (P) = unitInField S E u * (Q) ^ finrank F E ∧
      N (Q) = unitInField R F v * (P) := by
  have hc (r : R) : ι (algebraMap R F r) = η (algebraMap R S r) := by
    rw [← IsScalarTower.algebraMap_apply R F E, ← IsScalarTower.algebraMap_apply R S E]
  have := FaithfulSMul.of_field_isFractionRing R S F E
  have hd := local_degree R S F E
  rw [hf, mul_one] at hd
  have he := ValuationTheory.map_maximalIdeal_eq_pow_ramificationIdx
    (FaithfulSMul.algebraMap_injective R S)
  refine ⟨unitPart E hρ (j (P)), unitPart F hπ (N (Q)), ?_, ?_⟩
  · have ht := unitPart_mul_pow E hρ (j (P))
    rw [ord_map_uniformizer (algebraMap R S) (ι) hc hπ hρ he, hd, zpow_natCast] at ht
    exact ht.symm
  · have ht := unitPart_mul_pow F hπ (N (Q))
    rw [ord_norm R S hp hπ hρ, hf, ord_uniformizer, Nat.cast_one, one_mul, zpow_one] at ht
    exact ht.symm

theorem uniformizer_unit_sign (u : Sˣ) (v : Rˣ)
    (hu : j (P) = unitInField S E u * (Q) ^ finrank F E)
    (hv : N (Q) = unitInField R F v * (P)) :
    (-1 : (l)ˣ) ^ finrank F E * residueUnit S u * i (residueUnit R v) = -1 := by
  obtain ⟨f, he, hn⟩ := uniformizer_power_norm R S hp hf hπ hρ
  have ha : algebraMap R S π = (u : S) * ρ ^ finrank F E := by
    apply IsFractionRing.injective S E
    rw [← IsScalarTower.algebraMap_apply R S E, IsScalarTower.algebraMap_apply R F E,
      map_mul, map_pow]
    exact congrArg Units.val hu
  have hb : (v : R) = (-1) ^ finrank F E * f.coeff 0 := by
    apply mul_right_cancel₀ hπ.ne_zero
    apply IsFractionRing.injective R F
    rw [← hn, map_mul]
    exact congrArg Units.val hv.symm
  have hu' : (u : S) * aeval ρ f = -1 := by
    have := FaithfulSMul.of_field_isFractionRing R S F E
    have hz := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R S)).mpr hπ.ne_zero
    apply mul_left_cancel₀ hz
    rw [mul_neg_one, mul_left_comm, ← neg_eq_iff_eq_neg.mpr he, mul_neg, ← ha]
  have ht : residue S u * algebraMap k l (residue R (f.coeff 0)) = -1 := by
    have hg := congrArg (residue S) hu'
    have hc : (algebraMap k l).comp (residue R) = (residue S).comp (algebraMap R S) :=
      RingHom.ext fun _ => rfl
    rw [map_mul, map_aeval_eq_aeval_map hc, (residue_eq_zero_iff ρ).mpr hρ.not_isUnit,
      ← coeff_zero_eq_aeval_zero', coeff_map, map_neg, map_one] at hg
    exact hg
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]
  change (-1 : l) ^ finrank F E * residue S u * algebraMap k l (residue R v) = -1
  rw [hb, map_mul, map_pow, map_neg, map_one, map_mul, map_pow, map_neg, map_one,
    mul_mul_mul_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, ht]

end AlgebraicGeometry.RingMilnor.BassTate
