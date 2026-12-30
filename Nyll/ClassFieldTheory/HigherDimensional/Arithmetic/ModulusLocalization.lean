/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLocal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal

/-! # Congruence units in the actual local rings

The modulus condition is independent of the choice of local model.
In particular the localization may be the stalk of the structure sheaf
at the corresponding point of the number ring.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
    (I : Ideal (𝓞 K))

open RayClass ClassFieldTheory

open scoped WithZero

variable (v : HeightOneSpectrum (𝓞 K)) {A : Type*} [CommRing A] [Algebra (𝓞 K) A]
    [IsLocalization.AtPrime A v.asIdeal] (ι : A →ₐ[𝓞 K] K)

private theorem valuation_local_fraction (r : 𝓞 K) (d : v.asIdeal.primeCompl) :
    v.valuation K (ι (IsLocalization.mk' A r d)) = v.intValuation r := by
  have he := congrArg ι (IsLocalization.mk'_spec A r d)
  rw [map_mul, AlgHom.commutes, AlgHom.commutes] at he
  have hd : v.valuation K (algebraMap (𝓞 K) K d.val) = 1 :=
    (v.valuation_eq_one_iff_notMem (K := K)).mpr d.property
  have ht := congrArg (v.valuation K) he
  rwa [map_mul, hd, mul_one, v.valuation_of_algebraMap] at ht

/-- Unit test on a stalk, read by the normalized discrete valuation. -/
theorem isUnit_local_iff (a : A) :
    IsUnit a ↔ v.valuation K (ι a) = 1 := by
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq v.asIdeal.primeCompl a
  rw [IsLocalization.AtPrime.isUnit_mk'_iff, valuation_local_fraction,
    v.intValuation_eq_one_iff_mem_primeCompl]

/-- The image of the local units in the function field. -/
theorem exists_localUnit_iff (x : K) :
    (∃ a : Aˣ, ι (a : A) = x) ↔ v.valuation K x = 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact (isUnit_local_iff K v ι _).mp a.isUnit
  · intro hx
    obtain ⟨r, s, he⟩ := v.exists_primeCompl_mul_eq_of_integer x hx.le
    let a := IsLocalization.mk' A r s
    have ha : ι a = x := by
      have hh := congrArg ι (IsLocalization.mk'_spec A r s)
      rw [map_mul, AlgHom.commutes, AlgHom.commutes, ← he] at hh
      have hs : (s : 𝓞 K) ≠ 0 := fun h => s.property (h.symm ▸ v.asIdeal.zero_mem)
      exact mul_right_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hs) hh
    have hu := (isUnit_local_iff K v ι a).mpr (ha.symm ▸ hx)
    exact ⟨hu.unit, ha⟩

/-- Membership of an element of a localization in the extended ideal
is exactly the valuation bound at that prime. -/
theorem mem_localModulus_iff (hI : I ≠ ⊥) (a : A) :
    a ∈ I.map (algebraMap (𝓞 K) A) ↔
      v.valuation K (ι a) ≤ WithZero.exp (-(multiplicity v.asIdeal I : ℤ)) := by
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq v.asIdeal.primeCompl a
  rw [IsLocalization.mk'_mem_map_algebraMap_iff, valuation_local_fraction]
  constructor
  · rintro ⟨t, ht, htr⟩
    have hle : I ≤ v.asIdeal ^ multiplicity v.asIdeal I :=
      Ideal.dvd_iff_le.mp (pow_multiplicity_dvd _ _)
    have hb := (v.intValuation_le_pow_iff_mem (t * r) _).mpr (hle htr)
    rwa [map_mul, (v.intValuation_eq_one_iff_mem_primeCompl t).mpr ht, one_mul] at hb
  · intro hr
    have hfin : FiniteMultiplicity v.asIdeal I := FiniteMultiplicity.of_prime_left v.prime hI
    obtain ⟨J, he, hj⟩ := hfin.exists_eq_pow_mul_and_not_dvd
    obtain ⟨t, ht, hn⟩ := Set.not_subset_iff_exists_mem_notMem.mp
      (show ¬ (J : Set (𝓞 K)) ⊆ v.asIdeal from mt Ideal.dvd_iff_le.mpr hj)
    refine ⟨t, hn, ?_⟩
    rw [he, mul_comm t]
    exact Ideal.mul_mem_mul ((v.intValuation_le_pow_iff_mem r _).mp hr) ht

/-- The rational congruence subgroup for the finite modulus agrees with
the units of the local ring reducing to one modulo the extended ideal. -/
theorem mem_congruenceAt_iff (hI : I ≠ ⊥) (ι : A →ₐ[𝓞 K] K) (x : Kˣ) :
    x ∈ congruenceAt K I v ↔ ∃ a : Aˣ, ι (a : A) = (x : K) ∧
      ((a : A) - 1) ∈ I.map (algebraMap (𝓞 K) A) := by
  rw [mem_congruenceAt_valuation_iff, ← exists_localUnit_iff K v ι]
  constructor
  · rintro ⟨⟨a, ha⟩, hv⟩
    refine ⟨a, ha, ?_⟩
    rwa [mem_localModulus_iff K I v ι hI, map_sub, map_one, ha]
  · rintro ⟨a, ha, hv⟩
    rw [mem_localModulus_iff K I v ι hI, map_sub, map_one, ha] at hv
    exact ⟨⟨a, ha⟩, hv⟩

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
