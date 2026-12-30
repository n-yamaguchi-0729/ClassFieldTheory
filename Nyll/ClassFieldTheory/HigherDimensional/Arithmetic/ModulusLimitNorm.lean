/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLimitReduction

/-! # Norms on the projective limits of divisor classes

One may evaluate the norm at any pair of compatible levels. Different
choices of the upper level yield the same answer by lifting both
coordinates to a single idèle at a common refinement.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (U : Set (HeightOneSpectrum (𝓞 K))) (V : Set (HeightOneSpectrum (𝓞 L)))
    (h : ∀ w ∈ V, finitePlaceBelow (K := K) w ∈ U)

open IdeleGroup

local notation "C" => Classes K U
local notation "B" => Classes L V
local notation "D" => BoundaryIdeal K U
local notation "E" => BoundaryIdeal L V

open RayClass
open ProCGroups.InverseSystems

local notation "S" => modulusSystem K U
local notation "T" => modulusSystem L V

/-- Two projections of a compatible family have a common idèle representative. -/
theorem commonModulusRepresentative (I J : D) (x : (S).inverseLimit) :
    ∃ a : IdeleGroup K,
      (S).projection (OrderDual.toDual I) x = QuotientGroup.mk (modulusDivisor K I.val a) ∧
      (S).projection (OrderDual.toDual J) x = QuotientGroup.mk (modulusDivisor K J.val a) := by
  let M := jointBoundaryIdeal K U I J
  obtain ⟨a, ha⟩ := toModulusClasses_surjective K M.val ((S).projection (OrderDual.toDual M) x)
  have he (N : D) (hN : M ≤ N) :
      (S).projection (OrderDual.toDual N) x = toModulusClasses K N.val a := by
    have hp := (S).projection_compatible x (OrderDual.toDual N) (OrderDual.toDual M) hN
    change mapModulusClasses K M.val (J := N.val) hN M.property.1
      ((S).projection (OrderDual.toDual M) x) = _ at hp
    rw [← ha, mapModulusClasses_idele] at hp
    exact hp.symm
  exact ⟨a, he I (jointBoundaryIdeal_le_left K U I J),
    he J (jointBoundaryIdeal_le_right K U I J)⟩

omit [FiniteDimensional K L] in
/-- Compatibility on the lower levels does not require any particular
ordering between the two chosen upper levels. -/
theorem mapModulusClasses_norm_projection (I I' : D) (J J' : E) (hi : I ≤ I')
    (hc : (rayModulus L J.val).NormCompatible (rayModulus K I.val))
    (hc' : (rayModulus L J'.val).NormCompatible (rayModulus K I'.val))
    (x : (T).inverseLimit) :
    mapModulusClasses K I.val (J := I'.val) hi I.property.1
      (modulusNorm K L I.val J.val hc ((T).projection (OrderDual.toDual J) x)) =
    modulusNorm K L I'.val J'.val hc' ((T).projection (OrderDual.toDual J') x) := by
  obtain ⟨a, ha, hb⟩ := commonModulusRepresentative L V J J' x
  rw [ha, hb]
  erw [modulusNorm_idele K L I.val J.val hc a, modulusNorm_idele K L I'.val J'.val hc' a]
  exact mapModulusClasses_idele K I.val hi I.property.1 _

/-- Compute a lower coordinate using the explicit norm-compatible upper depth. -/
def modulusLimitNormStage (I : D) : (T).inverseLimit →ₜ* ModulusClasses K I.val :=
  let J := boundaryNormIdeal K L U V h I
  (modulusNorm K L I.val J.val (boundaryNormIdeal_compatible K L U V h I)).comp
    ((T).groupProjection (OrderDual.toDual J))

/-- The pushforward of compatible divisor classes under a finite field extension. -/
def modulusLimitNorm : (T).inverseLimit →ₜ* (S).inverseLimit :=
  (S).groupLift (fun i => modulusLimitNormStage K L U V h (OrderDual.ofDual i)) (by
    intro i j hij
    let I := OrderDual.ofDual i
    let J := OrderDual.ofDual j
    exact funext (mapModulusClasses_norm_projection K L U V J I
      (boundaryNormIdeal K L U V h J) (boundaryNormIdeal K L U V h I) hij
      (boundaryNormIdeal_compatible K L U V h J) (boundaryNormIdeal_compatible K L U V h I)))

@[simp]
theorem projection_modulusLimitNorm (I : D) (x : (T).inverseLimit) :
    (S).projection (OrderDual.toDual I) (modulusLimitNorm K L U V h x) =
      modulusLimitNormStage K L U V h I x := rfl

/-- Any compatible upper ideal can be used to evaluate a norm projection. -/
theorem projection_modulusLimitNorm_of_compatible (I : D) (J : E)
    (hc : (rayModulus L J.val).NormCompatible (rayModulus K I.val)) (x : (T).inverseLimit) :
    (S).projection (OrderDual.toDual I) (modulusLimitNorm K L U V h x) =
      modulusNorm K L I.val J.val hc ((T).projection (OrderDual.toDual J) x) := by
  have he := mapModulusClasses_norm_projection K L U V I I (boundaryNormIdeal K L U V h I) J
    le_rfl (boundaryNormIdeal_compatible K L U V h I) hc x
  rw [mapModulusClasses_refl] at he
  exact he

theorem modulusLimitNorm_reduction (a : B) :
    modulusLimitNorm K L U V h (modulusLimitReduction L V a) =
      modulusLimitReduction K U (classNorm K L U V h a) := by
  apply (S).ext
  intro i
  let I := OrderDual.ofDual i
  let J := boundaryNormIdeal K L U V h I
  have hc := boundaryNormIdeal_compatible K L U V h I
  exact (projection_modulusLimitNorm_of_compatible K L U V h I J hc _).trans
    (modulusNorm_reduction K L U V h I.val J.val hc I.property.1 J.property.1
      I.property.2 J.property.2 a)

theorem modulusLimitNorm_henselianReduction (a : henselianClasses L V) :
    modulusLimitNorm K L U V h (henselianModulusLimitReduction L V a) =
      henselianModulusLimitReduction K U (henselianNorm K L U V h a) :=
  modulusLimitNorm_reduction K L U V h a.val

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
