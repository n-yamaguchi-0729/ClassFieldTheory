/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferPolynomial
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! # Residues at the irreducible factors after scalar extension -/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open IsLocalRing Stacks.Chow Stacks.Chow.MonicIrreducibleOfDegree

attribute [local instance] Ideal.Quotient.field
  isDiscreteValuationRing_localizationAtPrime_polynomial

variable {F E : Type u} [Field F] [Field E] (φ : F →+* E)

local notation "P" => Polynomial.mapRingHom φ
local notation "R" => RatFunc F
local notation "S" => RatFunc E

attribute [local instance] localMap_isLocal

variable {d e : ℕ} {p : MonicIrreducibleOfDegree F d} {q : MonicIrreducibleOfDegree E e}
    (h : poly q ∣ (poly p).map φ)

local notation "A" => Ideal.span ({poly p} : Set (Polynomial F))
local notation "B" => Ideal.span ({poly q} : Set (Polynomial E))
local notation "D" => Localization.AtPrime (A)
local notation "T" => Localization.AtPrime (B)

theorem localMap_maximalIdeal_multiplicity :
    (maximalIdeal D).map (localMap φ h) =
      maximalIdeal T ^ multiplicity (poly q) ((poly p).map φ) := by
  have hf := (irreducible q).prime.finiteMultiplicity_iff_ne_zero.mpr
    ((monic p).map φ).ne_zero
  obtain ⟨b, hb, he⟩ := hf.exists_eq_pow_mul_and_not_dvd
  exact localMap_maximalIdeal φ h hb he

theorem monicIrreducibleResidue_eq_graded (x : MilnorKRing R) :
    monicIrreducibleResidue p x =
      milnorKRingMap (quotientRingEquivResidueField A).symm.toRingHom
        (gradedResidue R (irreducible_algebraMap_self (p := poly p)) x) := rfl

theorem residue_ratMap (x : MilnorKRing R) :
    monicIrreducibleResidue q (milnorKRingMap (ratMap φ) x) =
      multiplicity (poly q) ((poly p).map φ) •
        milnorKRingMap (factorMap φ h) (monicIrreducibleResidue p x) := by
  rw [monicIrreducibleResidue_eq_graded, monicIrreducibleResidue_eq_graded,
    gradedResidue_map (irreducible_algebraMap_self (p := poly p))
      (irreducible_algebraMap_self (p := poly q)) (localMap φ h) (ratMap φ)
      (ratMap_localMap φ h) (localMap_maximalIdeal_multiplicity φ h),
    map_nsmul, milnorKRingMap_comp_apply, factorMap_residue, milnorKRingMap_comp_apply]

end AlgebraicGeometry.RingMilnor.BassTate
