/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.OpenRepresentatives
public import Nyll.SchemeTheory.RingTheory.Localization.Fraction.FieldLocalization

/-! # Intrinsic localization criterion for a scalar -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.OpenBase

attribute [local instance] Scheme.smallNisnevichGrothendieck

open Stacks.EtaleCohomology (smallEtaleBaseChange)

open EtaleFundamentalGroups

private theorem map_congruence_unit {R B C K : Type u} [CommRing R] [CommRing B] [CommRing C]
    [Field K] [Algebra R B] [Algebra R C] [Algebra R K] [Algebra B K] [Algebra C K]
    [IsScalarTower R B K] [IsScalarTower R C K] (p : Ideal R) [p.IsPrime]
    [IsLocalization.AtPrime B p] (e : B →ₐ[R] C) (A : Ideal R) (a : K)
    (h : ∃ b : Bˣ, algebraMap B K b.val = a ∧ b.val - 1 ∈ A.map (algebraMap R B)) :
    ∃ c : Cˣ, algebraMap C K c.val = a ∧ c.val - 1 ∈ A.map (algebraMap R C) := by
  obtain ⟨b, hb, hm⟩ := h
  have he : (algebraMap C K).comp e.toRingHom = algebraMap B K := by
    apply IsLocalization.ringHom_ext p.primeCompl
    ext r
    change algebraMap C K (e (algebraMap R B r)) = algebraMap B K (algebraMap R B r)
    rw [e.commutes, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  refine ⟨Units.map e.toRingHom.toMonoidHom b, (DFunLike.congr_fun he b.val).trans hb, ?_⟩
  have h' := Ideal.mem_map_of_mem e.toRingHom hm
  rw [map_sub, map_one, Ideal.map_map,
    show e.toRingHom.comp (algebraMap R B) = algebraMap R C from RingHom.ext e.commutes] at h'
  exact h'

variable {X : Scheme.{u}} (R : Type u) [CommRing R] [IsDedekindDomain R]
    (j : Spec (.of R) ⟶ X) [IsOpenImmersion j]

variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap R K))
local notation "J" => specIdealSheafOrderIso R

attribute [local instance] Affine.dominant_spec_fraction

variable [IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ j)]
    [QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ j)]
    (I : X.IdealSheafData) (A : Ideal R) (hA : A ≠ ⊥) (hI : I.comap j = specIdealSheafOrderIso R A)
    (p : Ideal R) [p.IsMaximal] (hp : p ≠ ⊥)

local notation "z" => PrimeSpectrum.mk p inferInstance
local notation "P" => scalarDivisor (η ≫ j) I (baseObject X)
local notation "F" => divisorSheaf (η ≫ j) I

include hA hI hp in
theorem scalar_zero_iff_atPrime (B : Type u) [CommRing B] [Algebra R B]
    [IsLocalization.AtPrime B p] [Algebra B K] [IsScalarTower R B K] (a : Additive Kˣ) :
    AgreeAtPoint F (j z) (P a) 0 ↔
      ∃ c : Bˣ, algebraMap B K c.val = a.toMul.val ∧ c.val - 1 ∈ A.map (algebraMap R B) := by
  let L := Localization.AtPrime p
  let : Algebra L K := localizationAtPrimeToFractionFieldAlgebra (K := K) p
  have : IsScalarTower R L K := localizationAtPrimeToFractionField_isScalarTower p
  have : IsFractionRing L K := localizationAtPrimeToFractionField_isFractionRing p
  refine (scalar_zero_iff_local_unit R j K I A hA hI p hp a).trans ?_
  let e := IsLocalization.algEquiv p.primeCompl L B
  exact ⟨map_congruence_unit p e.toAlgHom A _, map_congruence_unit p e.symm.toAlgHom A _⟩

end HigherDimensionalClassFieldTheory.KatoSaito.OpenBase
