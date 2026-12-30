/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ClosedPointRepresentatives
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.BaseFractions
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLocalization
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusDivisors

/-! # Divisor germs at finite places of a number field -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich IsDedekindDomain
open HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.KatoSaito

variable (K : Type u) [Field K] [NumberField K] (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)

local notation "R" => 𝓞 K
local notation "V" => HeightOneSpectrum R
local notation "ξ" v:max => PrimeSpectrum.mk (HeightOneSpectrum.asIdeal v)
  (HeightOneSpectrum.isPrime v)
local notation "X" => Spec (CommRingCat.of R)
local notation "T" => baseObject X
local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap R K))
local notation "J" => specIdealSheafOrderIso R
local notation "F" => divisorSheaf η (J I)
local notation "P" => scalarDivisor η (J I) T
local notation "Dₘ" => globalDivisors η (J I)
local notation "A" v:max => Kˣ ⧸ congruenceAt K I v

attribute [local instance] Affine.dominant_spec_fraction

open EtaleFundamentalGroups

include hI in
/-- At a closed point the kernel of the scalar divisor map is precisely
the local congruence subgroup of the number field. -/
theorem scalar_zero_at_iff (v : V) (a : Additive Kˣ) :
    AgreeAtPoint F (ξ v) (P a) 0 ↔ a.toMul ∈ congruenceAt K I v := by
  let B := Localization.AtPrime v.asIdeal
  let : Algebra B K := localizationAtPrimeToFractionFieldAlgebra (K := K) v.asIdeal
  have : IsScalarTower R B K := localizationAtPrimeToFractionField_isScalarTower v.asIdeal
  have : IsFractionRing B K := localizationAtPrimeToFractionField_isFractionRing v.asIdeal
  let i : B →ₐ[R] K := IsScalarTower.toAlgHom R B K
  rw [mem_congruenceAt_iff K I v hI i a.toMul]
  constructor
  · exact Affine.local_unit_of_scalar_zero_at_closedPoint R K I hI v.asIdeal v.ne_bot a
  · rintro ⟨c, he, hc⟩
    exact Affine.scalar_zero_of_local_unit R K I v.asIdeal a c he hc

include hI in
theorem agree_scalars_at_iff (v : V) (a b : Additive Kˣ) :
    AgreeAtPoint F (ξ v) (P a) (P b) ↔
      (QuotientGroup.mk a.toMul : A v) = QuotientGroup.mk b.toMul := by
  rw [QuotientGroup.eq_iff_div_mem]
  refine Iff.trans AgreeAt.sub_eq_zero_iff.symm ?_
  rw [← map_sub P]
  exact scalar_zero_at_iff K I hI v (a - b)

/-- The value of a divisor at a finite place is a scalar modulo
local congruence units. It does not depend on a choice of uniformizer. -/
def localValue (D : Dₘ) (v : V) : A v :=
  QuotientGroup.mk
    (Affine.exists_scalar_at_closedPoint R K I hI v.asIdeal v.ne_bot D).choose.toMul

theorem localValue_eq_mk_iff (D : Dₘ) (v : V) (a : Additive Kˣ) :
    localValue K I hI D v = QuotientGroup.mk a.toMul ↔ AgreeAtPoint F (ξ v) D (P a) := by
  have h := (Affine.exists_scalar_at_closedPoint R K I hI v.asIdeal v.ne_bot D).choose_spec
  unfold localValue
  rw [← agree_scalars_at_iff K I hI v]
  exact ⟨fun t => h.trans t, fun t => h.symm.trans t⟩

theorem localValue_eq_one_iff (D : Dₘ) (v : V) :
    localValue K I hI D v = 1 ↔ AgreeAtPoint F (ξ v) D 0 := by
  have h := localValue_eq_mk_iff K I hI D v 0
  rw [map_zero P] at h
  exact h

theorem localValue_scalar (a : Additive Kˣ) (v : V) :
    localValue K I hI (P a) v = QuotientGroup.mk a.toMul :=
  (localValue_eq_mk_iff K I hI _ v a).mpr (AgreeAt.of_eq rfl)

theorem localValue_add (D E : Dₘ) (v : V) :
    localValue K I hI (D + E) v = localValue K I hI D v * localValue K I hI E v := by
  obtain ⟨a, ha⟩ := Affine.exists_scalar_at_closedPoint R K I hI v.asIdeal v.ne_bot D
  obtain ⟨b, hb⟩ := Affine.exists_scalar_at_closedPoint R K I hI v.asIdeal v.ne_bot E
  rw [(localValue_eq_mk_iff K I hI D v a).mpr ha, (localValue_eq_mk_iff K I hI E v b).mpr hb]
  apply (localValue_eq_mk_iff K I hI _ v (a + b)).mpr
  rw [map_add]
  exact ha.add hb

end HigherDimensionalClassFieldTheory.KatoSaito
