/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLimitIndex
public import Nyll.ProCGroups.InverseSystems.StagewiseIso
public import Nyll.ProCGroups.InverseSystems.SeparatingQuotientLimits

/-! # Inverse systems for a fixed arithmetic curve

The divisor presentation and the finite ray groups give isomorphic
systems over the same directed family of ideals. This comparison works
also in the presence of real places.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))

open ProCGroups.InverseSystems

local notation "B" => BoundaryIdeal K U

open RayClass

/-- Reduction of divisor classes along an inequality in the dual ideal order. -/
abbrev boundaryDivisorTransition {i j : (B)ᵒᵈ} (h : i ≤ j) :
    ModulusClasses K (OrderDual.ofDual j).val →* ModulusClasses K (OrderDual.ofDual i).val :=
  mapModulusClasses K (OrderDual.ofDual j).val h (OrderDual.ofDual j).property.1

/-- The projective system of local divisor classes with finite modulus. -/
abbrev modulusSystem : InverseSystem.{u, u} (I := (B)ᵒᵈ) where
  X i := ModulusClasses K (OrderDual.ofDual i).val
  topologicalSpace _ := inferInstance
  map {_ _} h := boundaryDivisorTransition K U h
  continuous_map _ := continuous_of_discreteTopology
  map_id i := funext (mapModulusClasses_refl K (OrderDual.ofDual i).val
    (OrderDual.ofDual i).property.1)
  map_comp {_ j k} hij hjk := funext
    (mapModulusClasses_trans K (OrderDual.ofDual k).val hjk (OrderDual.ofDual k).property.1
      hij (OrderDual.ofDual j).property.1)

instance modulusSystemIsGroupSystem : IsGroupSystem (modulusSystem K U) where
  map_one {_ _} h := map_one (boundaryDivisorTransition K U h)
  map_mul {_ _} h := map_mul (boundaryDivisorTransition K U h)
  map_inv {_ _} h := map_inv (boundaryDivisorTransition K U h)

/-- Reduction of ray classes along an inequality in the dual ideal order. -/
abbrev boundaryRayTransition {i j : (B)ᵒᵈ} (h : i ≤ j) :
    RayClassGroup (rayModulus K (OrderDual.ofDual j).val) →*
      RayClassGroup (rayModulus K (OrderDual.ofDual i).val) :=
  ClassFieldTheory.originalRayClassModulusProjection K
    (rayModulus_antitone K (OrderDual.ofDual j).val h (OrderDual.ofDual j).property.1)

/-- The projective system of classical finite ray class groups. -/
abbrev raySystem : InverseSystem.{u, u} (I := (B)ᵒᵈ) where
  X i := RayClassGroup (rayModulus K (OrderDual.ofDual i).val)
  topologicalSpace _ := inferInstance
  map {_ _} h := boundaryRayTransition K U h
  continuous_map {_ j} _ := by
    have := QuotientGroup.discreteTopology
      (isOpen_congruenceSubgroup (rayModulus K (OrderDual.ofDual j).val))
    exact continuous_of_discreteTopology
  map_id i := by
    funext x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ x
    rfl
  map_comp {_ _ _} _ _ := by
    funext x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ x
    rfl

instance raySystemIsGroupSystem : IsGroupSystem (raySystem K U) where
  map_one {_ _} h := map_one (boundaryRayTransition K U h)
  map_mul {_ _} h := map_mul (boundaryRayTransition K U h)
  map_inv {_ _} h := map_inv (boundaryRayTransition K U h)

/-- Stagewise comparison commuting with every change of modulus. -/
def modulusRaySystemIso : InverseSystem.InverseSystemIso (modulusSystem K U) (raySystem K U) where
  stageEquiv i := modulusRayContinuousEquiv K (OrderDual.ofDual i).val
  comm {i j} h a := modulusRayEquiv_map K (OrderDual.ofDual j).val
    (J := (OrderDual.ofDual i).val) h (OrderDual.ofDual j).property.1 a

/-- Comparison of the two limits with their projective limit topologies. -/
def modulusRayLimitEquiv :
    (modulusSystem K U).inverseLimit ≃ₜ* (raySystem K U).inverseLimit :=
  (modulusRaySystemIso K U).inverseLimitContinuousMulEquiv

@[simp]
theorem projection_modulusRayLimitEquiv (I : B) (x : (modulusSystem K U).inverseLimit) :
    (raySystem K U).projection (OrderDual.toDual I) (modulusRayLimitEquiv K U x) =
      modulusRayEquiv K I.val ((modulusSystem K U).projection (OrderDual.toDual I) x) :=
  (modulusRaySystemIso K U).projection_inverseLimitContinuousMulEquiv (OrderDual.toDual I) x

@[simp]
theorem projection_modulusRayLimitEquiv_symm (I : B) (x : (raySystem K U).inverseLimit) :
    (modulusSystem K U).projection (OrderDual.toDual I) ((modulusRayLimitEquiv K U).symm x) =
      (modulusRayEquiv K I.val).symm ((raySystem K U).projection (OrderDual.toDual I) x) :=
  (modulusRaySystemIso K U).projection_inverseLimitContinuousMulEquiv_symm
    (OrderDual.toDual I) x

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
