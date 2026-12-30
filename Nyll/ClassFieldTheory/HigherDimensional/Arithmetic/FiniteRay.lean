/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Divisors
public import Nyll.ProCGroups.Abelian.ComponentLift

/-! # Finite boundary congruences and positivity at the real places -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open RayClass ProCGroups.Abelian

variable (m : FiniteModulus K)

local notation "I" => IdeleGroup K
local notation "C" => IdeleClassGroup K
local notation "V" => HeightOneSpectrum (𝓞 K)
local notation "D" => Subgroup.connectedComponentOfOne C
local notation "N" => Modulus.narrowOfFinite m

/-- Finite local relations only. In particular this leaves the connected
archimedean contribution in the group. -/
def finiteRayUnits : Subgroup C :=
  (IdeleGroup.partsSubgroup ⊥ (finiteCongruenceSubgroup m)).map (IdeleGroup.toStandardClass K)

theorem finiteRayUnits_zero :
    finiteRayUnits K 0 = interiorUnitClasses K Set.univ := by
  rw [finiteRayUnits, finiteCongruenceSubgroup_zero, interiorUnitClasses]
  congr 1
  ext a
  simp only [mem_interiorUnits, IdeleGroup.mem_partsSubgroup, Subgroup.mem_bot,
    Set.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true, and_true]

/-- Positive infinite idèles land in the identity component, so no
complex-place relation and no real sign can be silently dropped. -/
theorem positive_mem_component (a : InfiniteIdeleGroup K)
    (ha : a ∈ narrowInfiniteCongruenceSubgroup (K := K)) :
    IdeleGroup.toStandardClass K (IdeleGroup.ofComponents a 1) ∈ D := by
  let f : InfiniteIdeleGroup K → C := fun x =>
    IdeleGroup.toStandardClass K (IdeleGroup.ofComponents x 1)
  have hc : Continuous f := (IdeleGroup.continuous_toStandardClass K).comp
    (IdeleGroup.continuous_ofComponents.comp (continuous_id.prodMk continuous_const))
  have h := (isConnected_narrowInfiniteCongruenceSubgroup (K := K)).image f hc.continuousOn
  have he : (1 : C) ∈ f '' (narrowInfiniteCongruenceSubgroup (K := K) :
      Set (InfiniteIdeleGroup K)) := by
    refine ⟨1, Subgroup.one_mem _, ?_⟩
    change IdeleGroup.toStandardClass K (IdeleGroup.ofComponents 1 1) = 1
    rw [IdeleGroup.ofComponents_one, map_one]
  exact h.isPreconnected.subset_connectedComponent he ⟨a, ha, rfl⟩

theorem finiteRayUnits_le_narrow : finiteRayUnits K m ≤ (N).congruenceSubgroup := by
  rw [finiteRayUnits, Modulus.congruenceSubgroup, Modulus.ideleCongruenceSubgroup_narrowOfFinite]
  apply Subgroup.map_mono
  apply le_trans _ le_sup_left
  exact inf_le_inf (Subgroup.comap_mono bot_le) le_rfl

/-- Adding the component imposes precisely the narrow ray modulus.
The principal subgroup in the classical definition is already killed. -/
theorem narrow_eq_sup_component :
    (N).congruenceSubgroup = finiteRayUnits K m ⊔ D := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    change z ∈ (N).ideleCongruenceSubgroup ⊔ IdeleGroup.principalSubgroup K at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp hz
    rw [Modulus.ideleCongruenceSubgroup_narrowOfFinite, IdeleGroup.mem_partsSubgroup] at ha
    have hb' : IdeleGroup.toStandardClass K b = 1 :=
      (IdeleGroup.toStandardClass_eq_one_iff K b).mpr hb
    erw [map_mul, hb', mul_one (IdeleGroup.toStandardClass K a),
      IdeleGroup.eq_ofComponents_mul a, map_mul]
    refine Subgroup.mul_mem _ ((le_sup_right : D ≤ finiteRayUnits K m ⊔ D)
      (positive_mem_component K _ ha.1))
      ((le_sup_left : finiteRayUnits K m ≤ finiteRayUnits K m ⊔ D) ?_)
    refine ⟨_, ?_, rfl⟩
    rw [SetLike.mem_coe, IdeleGroup.mem_partsSubgroup, IdeleGroup.infinitePart_ofComponents,
      IdeleGroup.finiteCoordinates_ofComponents]
    exact ⟨Subgroup.one_mem _, ha.2⟩
  · apply sup_le (finiteRayUnits_le_narrow K m)
    have ho := isOpen_congruenceSubgroup (Modulus.narrowOfFinite m)
    exact isPreconnected_connectedComponent.subset_isClopen
      ⟨(N).congruenceSubgroup.isClosed_of_isOpen ho, ho⟩
      ⟨1, mem_connectedComponent, Subgroup.one_mem _⟩

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
