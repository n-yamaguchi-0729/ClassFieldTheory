/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.DivisorClass
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Ordinary

/-! # Removing the boundary of a horizontal arithmetic curve -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))

local notation "I" => IdeleGroup K
local notation "C" => IdeleClassGroup K
local notation "V" => HeightOneSpectrum (𝓞 K)

/-- The divisor at the primes in the open. -/
def interiorDivisor : I →* Divisors K U :=
  (divisor K U).comp IdeleGroup.finiteCoordinates

/-- Full local groups at the missing primes and at infinity, modulo
the relations in the arithmetic class group. -/
def boundaryClasses : Subgroup (Classes K U) :=
  (interiorDivisor K U).ker.map (fromIdele K U).toMonoidHom

theorem isOpen_boundaryClasses : IsOpen (boundaryClasses K U : Set (Classes K U)) := by
  rw [boundaryClasses, Subgroup.coe_map]
  apply isOpenMap_fromIdele K U
  have hc : Continuous (interiorDivisor K U) :=
    (continuous_divisor K U).comp IdeleGroup.continuous_finiteCoordinates
  exact (isOpen_discrete ({1} : Set (Divisors K U))).preimage hc

theorem boundaryClasses_univ : boundaryClasses K Set.univ = archimedean K := by
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    change divisor K Set.univ (IdeleGroup.finiteCoordinates a) = 1 at ha
    have hu := (divisor_eq_one_iff K Set.univ _).mp ha
    change fromIdele K Set.univ a ∈ archimedean K
    rw [fromIdele_integral_finite K (fun v => hu v trivial)]
    exact archimedean_mem K _
  · apply Subgroup.map_mono
    intro a ha
    change IdeleGroup.finiteCoordinates a = 1 at ha
    change divisor K Set.univ (IdeleGroup.finiteCoordinates a) = 1
    rw [ha, map_one]

/-- The preimage in idèles is given by a single global element
with the specified interior valuations. -/
theorem fromIdele_mem_boundaryClasses_iff (a : I) :
    fromIdele K U a ∈ boundaryClasses K U ↔ ∃ x : Kˣ,
      interiorDivisor K U a = interiorDivisor K U (IdeleGroup.principalIdele K x) := by
  have h : interiorUnits K U ≤ (interiorDivisor K U).ker := by
    intro b hb
    change divisor K U (IdeleGroup.finiteCoordinates b) = 1
    exact (divisor_eq_one_iff K U _).mpr (fun v _ => ((mem_interiorUnits K U b).mp hb).2.1 v)
  change a ∈ (boundaryClasses K U).comap (fromIdele K U).toMonoidHom ↔ _
  rw [boundaryClasses, Subgroup.comap_map_eq, fromIdele_ker, ← sup_assoc, sup_eq_left.mpr h,
    Subgroup.mem_sup]
  constructor
  · rintro ⟨b, hb, _, ⟨x, rfl⟩, rfl⟩
    rw [map_mul, MonoidHom.mem_ker.mp hb, one_mul]
    exact ⟨x, rfl⟩
  · rintro ⟨x, he⟩
    let b := IdeleGroup.principalIdele K x
    refine ⟨a / b, ?_, b, ⟨x, rfl⟩, div_mul_cancel _ _⟩
    rw [MonoidHom.mem_ker, map_div, div_eq_one]
    exact he

theorem divisorClass_mem_boundaryClasses_iff (hU : Uᶜ.Finite) (d : Divisors K U) :
    divisorClass K U hU d ∈ boundaryClasses K U ↔
      ∃ x : Kˣ, d = interiorDivisor K U (IdeleGroup.principalIdele K x) := by
  let c : Coordinates K U := (1, 1, d)
  let a := coordinateSection K U hU c
  have ha : coordinates K U a = c := coordinates_section K U hU c
  have he : divisorClass K U hU d = fromIdele K U a := by
    change fromCoordinates K U hU c = _
    rw [← ha, fromCoordinates_apply]
  have hd : interiorDivisor K U a = d := congrArg (fun y => y.2.2) ha
  rw [he, fromIdele_mem_boundaryClasses_iff, hd]

/-- Interior divisors generate after killing the full boundary. -/
theorem exists_divisor_mod_boundary (hU : Uᶜ.Finite) (b : Classes K U) :
    ∃ d, b / divisorClass K U hU d ∈ boundaryClasses K U := by
  obtain ⟨a, rfl⟩ := surjective_fromIdele K U b
  let d := interiorDivisor K U a
  let c : Coordinates K U := (1, 1, d)
  let a' := coordinateSection K U hU c
  have ha : coordinates K U a' = c := coordinates_section K U hU c
  have hd : interiorDivisor K U a' = d := congrArg (fun y => y.2.2) ha
  refine ⟨d, ?_⟩
  change fromIdele K U a / fromCoordinates K U hU c ∈ _
  rw [← ha, fromCoordinates_apply, ← map_div]
  refine ⟨a / a', ?_, rfl⟩
  change interiorDivisor K U (a / a') = 1
  rw [map_div, hd, div_eq_one]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
