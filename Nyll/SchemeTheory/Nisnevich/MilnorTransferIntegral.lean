/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferRoots
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# Integral conjugates and reduction of a minimal polynomial

For a finite extension of discrete valuation rings we restrict each
field embedding to the integral closure. A monic minimal polynomial
of an integral generator retains the full list of conjugates, with
multiplicities, both over the ring and after reduction.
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

variable (σ : E →ₐ[F] E)

/-- Restriction of a conjugation to the integral closure. -/
def integralConjugate : S ≃ₐ[R] S :=
  galRestrict R F E S (AlgEquiv.ofBijective σ σ.bijective)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsLocalHom (algebraMap R S)] in
theorem integralConjugate_apply (a : S) :
    η (integralConjugate R S σ a) = σ (η a) :=
  algebraMap_galRestrict'_apply R S S σ a

/-- The conjugation induced on the residue field. -/
def residueConjugate : l →ₐ[k] l :=
  (ResidueField.mapAlgEquiv' (integralConjugate R S σ)).toAlgHom

theorem residueConjugate_apply (a : S) :
    residueConjugate R S σ (residue S a) = residue S (integralConjugate R S σ a) := rfl

theorem tameResidue_conjugate {n : ℕ} (x : K E (n + 1)) :
    tameResidue S E n (map σ.toRingHom (n + 1) x) =
      map (residueConjugate R S σ).toRingHom n (tameResidue S E n x) := by
  let e := (integralConjugate R S σ).toRingEquiv
  let : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
  exact DFunLike.congr_fun (tameResidue_naturality_of_unramified e.toRingHom σ.toRingHom
    (fun a => (integralConjugate_apply R S σ a).symm)
    (map_ringEquiv_maximalIdeal e) n) x

open Polynomial

variable [hN : Normal F E] (b : PowerBasis F E) {a : S} (hb : b.gen = algebraMap S E a)

include hb

omit [IsLocalHom (algebraMap R S)] in
theorem integral_minpoly_eq_prod :
    (minpoly R a).map (algebraMap R S) =
      (∏ τ : E →ₐ[F] E, (X - C (integralConjugate R S τ a))) ^ genMultiplicity b := by
  apply Polynomial.map_injective (η) (IsFractionRing.injective S E)
  have he := minpoly_eq_prod_conjugates b (hN.splits _)
  have hi := Algebra.IsIntegral.isIntegral (R := R) a
  rw [hb, minpoly.isIntegrallyClosed_eq_field_fractions F E hi, Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq R F E] at he
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq R S E, he, Polynomial.map_pow,
    Polynomial.map_prod]
  exact congrArg (· ^ genMultiplicity b) (Finset.prod_congr rfl fun τ _ => by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, integralConjugate_apply])

theorem residue_minpoly_eq_prod :
    ((minpoly R a).map (residue R)).map (algebraMap k l) =
      (∏ τ : E →ₐ[F] E, (X - C (residueConjugate R S τ (residue S a)))) ^
        genMultiplicity b := by
  have hc : (algebraMap k l).comp (residue R) = (residue S).comp (algebraMap R S) :=
    RingHom.ext fun _ => rfl
  rw [Polynomial.map_map, hc, ← Polynomial.map_map, integral_minpoly_eq_prod R S b hb,
    Polynomial.map_pow, Polynomial.map_prod]
  exact congrArg (· ^ genMultiplicity b) (Finset.prod_congr rfl fun τ _ => by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, residueConjugate_apply])

end AlgebraicGeometry.RingMilnor.BassTate
