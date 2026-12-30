/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.FiniteRay
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.AbelianConductorExactness

/-! # Interior unit relations and unramifiedness of finite abelian extensions -/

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

open GlobalClassFieldTheory.GlobalClassFields RayClass

/-- A local unit at an interior point is killed, with all other
coordinates equal to one. -/
theorem localUnits_le (v : V) (hv : v ∈ U) :
    localHigherUnitClassSubgroup v 0 ≤ interiorUnitClasses K U := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨IdeleGroup.finitePlaceIdele v x, ?_, IdeleGroup.toStandardClass_finitePlaceIdele v x⟩
  rw [SetLike.mem_coe, mem_interiorUnits]
  refine ⟨IdeleGroup.infinitePart_finitePlaceIdele v x, ?_, ?_⟩
  · intro w
    change IdeleGroup.finiteComponent w (IdeleGroup.finitePlaceIdele v x) ∈
      (w.adicCompletionIntegers K).units
    by_cases hw : w = v
    · subst w
      rw [IdeleGroup.finitePlaceIdele_finiteComponent_same]
      change x ∈ ClassFieldTheory.rayLocalHigherUnitGroup v 0 at hx
      rwa [ClassFieldTheory.rayLocalHigherUnitGroup_zero] at hx
    · rw [IdeleGroup.finitePlaceIdele_finiteComponent_of_ne v w x hw]
      exact Subgroup.one_mem _
  · intro w hw
    exact IdeleGroup.finitePlaceIdele_finiteComponent_of_ne v w x (by rintro rfl; contradiction)

theorem interiorUnitClasses_le_finiteRayUnits (m : FiniteModulus K) (h : ∀ v ∈ U, m v = 0) :
    interiorUnitClasses K U ≤ finiteRayUnits K m := by
  apply Subgroup.map_mono
  intro x hx
  obtain ⟨hi, hf, he⟩ := (mem_interiorUnits K U x).mp hx
  refine ⟨hi, ?_⟩
  intro v
  by_cases hv : v ∈ U
  · rw [h v hv, ClassFieldTheory.rayLocalHigherUnitGroup_zero]
    exact hf v
  · change IdeleGroup.finiteComponent v x ∈ ClassFieldTheory.rayLocalHigherUnitGroup v (m v)
    rw [he v hv]
    exact Subgroup.one_mem _

/-- The conductor of a class quotient is supported on the missing finite
places precisely when the quotient is defined on this arithmetic curve. -/
theorem interiorUnitClasses_le_iff_conductor (H : ConductorialSubgroup K) :
    interiorUnitClasses K U ≤ H.val ↔ ∀ v ∈ U, v ∉ H.narrowFiniteConductor.support := by
  constructor
  · intro h v hv
    rw [H.mem_narrowFiniteConductor_support_iff_not_localHigherUnitClassSubgroup_zero_le]
    exact not_not.mpr ((localUnits_le K U v hv).trans h)
  · intro h
    refine (interiorUnitClasses_le_finiteRayUnits K U H.narrowFiniteConductor ?_).trans
      ((finiteRayUnits_le_narrow K H.narrowFiniteConductor).trans
        H.narrowFiniteConductor_isDefiningModulus)
    exact fun v hv => Finsupp.notMem_support_iff.mp (h v hv)

theorem interiorUnitClasses_le_iff_local (H : Subgroup C) (ho : IsOpen (H : Set C)) :
    interiorUnitClasses K U ≤ H ↔ ∀ v ∈ U, localHigherUnitClassSubgroup v 0 ≤ H := by
  let J : ConductorialSubgroup K := ⟨H, exists_congruenceSubgroup_le_of_isOpen H ho⟩
  rw [interiorUnitClasses_le_iff_conductor K U J]
  simp only [J.mem_narrowFiniteConductor_support_iff_not_localHigherUnitClassSubgroup_zero_le,
    not_not]
  rfl

variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L]

/-- Global norms contain exactly the required interior units when every
prime lying above an interior point is unramified. -/
theorem interiorUnitClasses_le_norm_iff :
    interiorUnitClasses K U ≤ (ideleClassNorm K L).range ↔
      ∀ v ∈ U, ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
        Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  have he := interiorUnitClasses_le_iff_conductor K U
    (ideleClassNormConductorialSubgroup (K := K) (L := L))
  change _ ↔ ∀ v ∈ U, v ∉ (ideleClassNormNarrowFiniteConductor (K := K) (L := L)).support at he
  rw [ideleClassNorm_narrowFiniteConductor_support_eq_ramifiedBaseFinitePlaces] at he
  simp only [mem_ramifiedBaseFinitePlaces_iff, not_exists, not_and, not_not] at he
  exact he

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
