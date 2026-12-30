/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianModulusCofinal
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Ordinary

/-! # The archimedean relations omitted by finite ideals

Passing from a narrow modulus to its finite part alone kills precisely the
image of the full archimedean group. The same assertion holds inside the
henselian subgroup, since both parts of a henselian idèle are henselian.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))

open RayClass GlobalClassFieldTheory.GlobalClassFields

local notation "C" => Classes K U
local notation "H" => henselianClasses K U
local notation "q" => ContinuousMonoidHom.toMonoidHom (fromIdeleClass K U)

open IdeleGroup

/-- The classes represented by idèles trivial at every finite prime. -/
def archimedeanClasses : Subgroup C :=
  (finiteCoordinates (K := K)).ker.map (fromIdele K U).toMonoidHom

@[simp]
theorem archimedeanClasses_univ : archimedeanClasses K Set.univ = archimedean K := rfl

theorem infinite_mem_henselianIdeles (a : henselianIdeles K U) :
    ofComponents (infinitePart a.val) 1 ∈ henselianIdeles K U := by
  rw [mem_henselianIdeles]
  constructor
  · intro w
    rw [infiniteComponent_apply, infinitePart_ofComponents]
    exact ((mem_henselianIdeles K U a.val).mp a.property).1 w
  · intro v _
    rw [finiteComponent_apply, finiteCoordinates_ofComponents]
    exact isAlgebraic_one

variable (m : FiniteModulus K)

local notation "F" => Modulus.ofFinite m
local notation "N" => Modulus.narrowOfFinite m

private theorem finite_mem_narrow {a : IdeleGroup K} (ha : a ∈ (F).ideleCongruenceSubgroup) :
    ofComponents 1 (finiteCoordinates a) ∈ (N).ideleCongruenceSubgroup := by
  rw [Modulus.mem_ideleCongruenceSubgroup_iff, infinitePart_ofComponents,
    finiteCoordinates_ofComponents]
  exact ⟨Subgroup.one_mem _, ((F).mem_ideleCongruenceSubgroup_iff a).mp ha |>.2⟩

theorem map_ofFinite_congruence_eq_sup :
    (F).congruenceSubgroup.map q =
      (N).congruenceSubgroup.map q ⊔ archimedeanClasses K U := by
  rw [map_rayCongruenceSubgroup, map_rayCongruenceSubgroup]
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    rw [eq_ofComponents_mul a, map_mul, mul_comm]
    exact Subgroup.mem_sup.mpr
      ⟨_, ⟨_, finite_mem_narrow K m ha, rfl⟩,
        _, ⟨_, finiteCoordinates_ofComponents (infinitePart a) 1, rfl⟩, rfl⟩
  · have hm : F ≤ N := ⟨le_rfl, Finset.empty_subset _⟩
    apply sup_le (Subgroup.map_mono (Modulus.ideleCongruenceSubgroup_antitone hm))
    apply Subgroup.map_mono
    intro a ha
    rw [Modulus.mem_ideleCongruenceSubgroup_iff, Modulus.mem_infiniteCongruenceSubgroup_iff,
      MonoidHom.mem_ker.mp ha]
    exact ⟨fun v hv => (Finset.notMem_empty v hv).elim, Subgroup.one_mem _⟩

/-- No additional congruence relation appears when one works with
henselian idèles and forgets the sign conditions. -/
theorem henselianRayRelations_ofFinite :
    henselianRayRelations K U F = henselianRayRelations K U N ⊔
      (archimedeanClasses K U).comap (H).subtype := by
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    let b := ofComponents (infinitePart a.val) 1
    let c := ofComponents 1 (finiteCoordinates a.val)
    have hb : b ∈ henselianIdeles K U := infinite_mem_henselianIdeles K U a
    have he : a.val = b * c := eq_ofComponents_mul a.val
    have hc : c ∈ henselianIdeles K U :=
      ((henselianIdeles K U).mul_mem_cancel_left hb).mp (he ▸ a.property)
    have ha' : a = ⟨b, hb⟩ * (⟨c, hc⟩ : henselianIdeles K U) := Subtype.ext he
    rw [ha', map_mul, mul_comm]
    exact Subgroup.mem_sup.mpr
      ⟨_, ⟨⟨c, hc⟩, finite_mem_narrow K m ha, rfl⟩,
        _, ⟨b, finiteCoordinates_ofComponents (infinitePart a.val) 1, rfl⟩, rfl⟩
  · rw [← comap_rayCongruenceSubgroup, ← comap_rayCongruenceSubgroup,
      map_ofFinite_congruence_eq_sup]
    exact sup_le (Subgroup.comap_mono le_sup_left) (Subgroup.comap_mono le_sup_right)

/-- An open subgroup comes from a finite ideal exactly when it contains
the full archimedean image, including the real sign contributions. -/
theorem exists_modulusReduction_ker_le_iff (S : Subgroup C) (ho : IsOpen (S : Set C)) :
    (∃ I : Ideal (𝓞 K), ∃ hI : I ≠ ⊥, ∃ h : ∀ v ∈ U, ¬ I ≤ v.asIdeal,
      (modulusReduction K U I hI h).toMonoidHom.ker ≤ S) ↔ archimedeanClasses K U ≤ S := by
  constructor
  · rintro ⟨I, hI, h, hle⟩
    rw [modulusReduction_ker] at hle
    refine le_trans ?_ hle
    change archimedeanClasses K U ≤
      (Modulus.ofFinite (rayModulus K I).finitePart).congruenceSubgroup.map q
    rw [map_ofFinite_congruence_eq_sup]
    exact le_sup_right
  · intro hS
    obtain ⟨n, hn, hle⟩ := exists_narrowRayRelations_le K U S ho
    refine ⟨modulusIdeal K n, modulusIdeal_ne_bot K n, modulusIdeal_supported K U n hn, ?_⟩
    rw [modulusReduction_ker, rayModulus_modulusIdeal, map_ofFinite_congruence_eq_sup]
    exact sup_le hle hS

/-- The same criterion for the open subgroups of the henselian classes. -/
theorem exists_henselianModulusReduction_ker_le_iff (hU : Uᶜ.Finite) (S : Subgroup H)
    (ho : IsOpen (S : Set H)) :
    (∃ I : Ideal (𝓞 K), ∃ hI : I ≠ ⊥, ∃ h : ∀ v ∈ U, ¬ I ≤ v.asIdeal,
      (henselianModulusReduction K U I hI h).toMonoidHom.ker ≤ S) ↔
        (archimedeanClasses K U).comap (H).subtype ≤ S := by
  constructor
  · rintro ⟨I, hI, h, hle⟩
    rw [henselianModulusReduction_ker] at hle
    refine le_trans ?_ hle
    change _ ≤ henselianRayRelations K U (Modulus.ofFinite (rayModulus K I).finitePart)
    rw [henselianRayRelations_ofFinite]
    exact le_sup_right
  · intro hS
    obtain ⟨n, hn, hle⟩ := exists_henselianNarrowRayRelations_le K U hU S ho
    refine ⟨modulusIdeal K n, modulusIdeal_ne_bot K n, modulusIdeal_supported K U n hn, ?_⟩
    rw [henselianModulusReduction_ker, rayModulus_modulusIdeal, henselianRayRelations_ofFinite]
    exact sup_le hle hS

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
