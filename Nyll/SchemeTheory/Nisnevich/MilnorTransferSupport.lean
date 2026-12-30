/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferFactor
public import Mathlib.RingTheory.Ideal.MonicSpan

/-!
# Support after extending scalars on the rational function field

A point of the new line may lie over the generic point when the field
extension is transcendental. In that case all the original rational
functions are units in its local ring.
-/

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

open scoped nonZeroDivisors

variable {d e : ℕ} {p : MonicIrreducibleOfDegree F d} {q : MonicIrreducibleOfDegree E e}
    (h : poly q ∣ (poly p).map φ)

local notation "A" => Ideal.span ({poly p} : Set (Polynomial F))
local notation "B" => Ideal.span ({poly q} : Set (Polynomial E))
local notation "D" => Localization.AtPrime (A)
local notation "T" => Localization.AtPrime (B)

theorem ratMap_factors_of_comap_bot (hc : (B).comap (P) = ⊥) :
    ∃ j : R →+* T, ratMap φ = (algebraMap T S).comp j := by
  let i := (algebraMap (Polynomial E) T).comp (P)
  have hi (z : (Polynomial F)⁰) : IsUnit (i z) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff T B _).mpr
    apply Ideal.mem_primeCompl_iff.mpr
    intro hz
    have ht : (z : Polynomial F) ∈ (B).comap (P) := hz
    rw [hc, Ideal.mem_bot] at ht
    exact nonZeroDivisors.ne_zero z.property ht
  refine ⟨(IsLocalization.lift hi : R →+* T), ?_⟩
  apply IsFractionRing.ringHom_ext («A» := Polynomial F)
  intro x
  rw [ratMap_poly, RingHom.comp_apply, IsLocalization.lift_eq]
  exact IsScalarTower.algebraMap_apply (Polynomial E) T S (x.map φ)

theorem residue_ratMap_eq_zero_of_comap_bot (hc : (B).comap (P) = ⊥)
    (x : MilnorKRing R) :
    monicIrreducibleResidue q (milnorKRingMap (ratMap φ) x) = 0 := by
  obtain ⟨j, hj⟩ := ratMap_factors_of_comap_bot φ hc
  rw [hj, monicIrreducibleResidue_apply, dvrMilnorShiftMap_milnorKRingMap_units,
    MilnorKShift.shift_ofMilnorK, map_zero]

theorem exists_polynomial_under_factor (hc : (B).comap (P) ≠ ⊥) :
    ∃ m : ℕ, ∃ r : MonicIrreducibleOfDegree F m, poly q ∣ (poly r).map φ := by
  obtain ⟨b, hb, he⟩ := Polynomial.exists_monic_span _ hc
  have hp : (Ideal.span {b}).IsPrime := he ▸ (inferInstance : ((B).comap (P)).IsPrime)
  have hi : Irreducible b := ((Ideal.span_singleton_prime hb.ne_zero).mp hp).irreducible
  refine ⟨b.natDegree, ⟨b, hb, hi, rfl⟩, Ideal.mem_span_singleton.mp ?_⟩
  change b ∈ (B).comap (P)
  rw [he]
  exact Ideal.mem_span_singleton_self _

theorem residue_ratMap_single_eq_zero
    {x : MilnorKRing R} {α : MilnorKRing (Polynomial F ⧸ A)}
    (hx : IsSingleResidueLift p α x) (hne : ¬poly q ∣ (poly p).map φ) :
    monicIrreducibleResidue q (milnorKRingMap (ratMap φ) x) = 0 := by
  by_cases hc : (B).comap (P) = ⊥
  · exact residue_ratMap_eq_zero_of_comap_bot φ hc _
  obtain ⟨m, r, hr⟩ := exists_polynomial_under_factor φ hc
  have he : poly r ≠ poly p := fun h' => hne (h' ▸ hr)
  rw [residue_ratMap φ hr, hx.2 m r he, map_zero, smul_zero]

end AlgebraicGeometry.RingMilnor.BassTate
