/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLimitReduction
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianArchimedean

/-! # Real signs in the arithmetic fundamental group

At a real place the classes of the two connected components act through
an element of order dividing two. Their joint image is finite and hence
closed. A finite quotient comes from a finite ideal alone precisely when
these real signs act trivially.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicGeometry.FiniteEtale
open ProCGroups.InverseSystems

variable {X : Scheme.{u}} [IsIntegral X]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    {L : Type u} [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ X)

local notation "U" => places K (Set.range j)
local notation "C" => Classes K U
local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => curveReciprocity K j z
local notation "B" => BoundaryIdeal K U

open RayClass IdeleGroup

theorem infinitePositive_le_curveReciprocity_ker :
    narrowInfiniteCongruenceSubgroup (K := K) ≤
      (((ρ).toMonoidHom.comp (fromIdele K U).toMonoidHom).comp infiniteToIdele).ker := by
  intro a ha
  have hc : Continuous (fromIdeleClass K U) := (fromIdeleClass K U).continuous
  have h := hc.mapsTo_connectedComponent 1 (positive_mem_component K a ha)
  rw [map_one] at h
  change fromIdele K U (ofComponents a 1) ∈ (ρ).toMonoidHom.ker
  rw [curveReciprocity_ker]
  exact h

/-- The real sign group acts on the abelian fundamental group by reciprocity. -/
def curveSign : realSignGroup K →* Π :=
  QuotientGroup.lift _ _ (infinitePositive_le_curveReciprocity_ker K j z)

@[simp]
theorem curveSign_mk (a : InfiniteIdeleGroup K) :
    curveSign K j z (QuotientGroup.mk a) = ρ (fromIdele K U (ofComponents a 1)) := rfl

theorem curveSign_range :
    (curveSign K j z).range = (archimedeanClasses K U).map (ρ).toMonoidHom := by
  apply le_antisymm
  · rintro _ ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ b
    exact ⟨_, ⟨_, finiteCoordinates_ofComponents a 1, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨QuotientGroup.mk (infinitePart a), ?_⟩
    rw [curveSign_mk, ← MonoidHom.mem_ker.mp ha, ofComponents_parts]
    rfl

theorem finite_curveSign_range : ((curveSign K j z).range : Set Π).Finite := by
  rw [MonoidHom.coe_range]
  exact Set.finite_range _

theorem curveSign_sq (s : realSignGroup K) : curveSign K j z s ^ 2 = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ s
  rw [← map_pow, ← map_pow]
  suffices h : QuotientGroup.mk' (narrowInfiniteCongruenceSubgroup (K := K)) (a ^ 2) = 1 by
    rw [h, map_one]
  have hp : a ^ 2 ∈ narrowInfiniteCongruenceSubgroup (K := K) := by
    rw [mem_narrowInfiniteCongruenceSubgroup_iff, map_pow]
    intro v
    rw [Pi.pow_apply, mem_infinitePositiveSubgroup_iff]
    intro hv
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact sq_pos_of_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _))
  exact (QuotientGroup.eq_one_iff _).mpr hp

/-- Open subgroups containing the real signs are exactly the ones containing
a finite-ideal congruence kernel on the fundamental group. -/
theorem exists_fundamentalModulusReduction_ker_le_iff (S : Subgroup Π)
    (ho : IsOpen (S : Set Π)) :
    (∃ I : B, (fundamentalModulusReduction K j z I).toMonoidHom.ker ≤ S) ↔
      (curveSign K j z).range ≤ S := by
  rw [curveSign_range, Subgroup.map_le_iff_le_comap, ← exists_modulusReduction_ker_le_iff
    K U _ (ho.preimage (ρ).continuous)]
  constructor
  · rintro ⟨I, hI⟩
    refine ⟨I.val, I.property.1, I.property.2, ?_⟩
    intro a ha
    apply hI
    exact MonoidHom.mem_ker.mpr ((fundamentalModulusReduction_curveReciprocity K j z I a).trans
      (MonoidHom.mem_ker.mp ha))
  · rintro ⟨I, hI, h, hle⟩
    let J : B := ⟨I, hI, h⟩
    refine ⟨J, ?_⟩
    intro g hg
    obtain ⟨a, rfl⟩ := curveReciprocity_surjective K j z g
    apply hle
    exact MonoidHom.mem_ker.mpr
      ((fundamentalModulusReduction_curveReciprocity K j z J a).symm.trans
        (MonoidHom.mem_ker.mp hg))

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
