/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLimitNorm

/-! # Pushforward on the finite ray class limit

The pushforward on divisor families transports to the classical ray norm
at every compatible pair of ideals, regardless of the chosen lift used
to define the map.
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

local notation "A" => raySystem K U
local notation "Z" => raySystem L V

/-- The norm on compatible families of finite ray classes. -/
def rayLimitNorm : (Z).inverseLimit →ₜ* (A).inverseLimit where
  toMonoidHom := (modulusRayLimitEquiv K U).toMulEquiv.toMonoidHom.comp
    ((modulusLimitNorm K L U V h).toMonoidHom.comp
      (modulusRayLimitEquiv L V).symm.toMulEquiv.toMonoidHom)
  continuous_toFun := (modulusRayLimitEquiv K U).continuous.comp
    ((modulusLimitNorm K L U V h).continuous.comp (modulusRayLimitEquiv L V).symm.continuous)

@[simp]
theorem rayLimitNorm_modulusRayLimitEquiv (x : (T).inverseLimit) :
    rayLimitNorm K L U V h (modulusRayLimitEquiv L V x) =
      modulusRayLimitEquiv K U (modulusLimitNorm K L U V h x) :=
  congrArg (fun y => modulusRayLimitEquiv K U (modulusLimitNorm K L U V h y))
    ((modulusRayLimitEquiv L V).symm_apply_apply x)

@[simp]
theorem modulusRayLimitEquiv_symm_norm (x : (Z).inverseLimit) :
    (modulusRayLimitEquiv K U).symm (rayLimitNorm K L U V h x) =
      modulusLimitNorm K L U V h ((modulusRayLimitEquiv L V).symm x) :=
  (modulusRayLimitEquiv K U).symm_apply_apply _

theorem projection_rayLimitNorm_of_compatible (I : D) (J : E)
    (hc : (rayModulus L J.val).NormCompatible (rayModulus K I.val)) (x : (Z).inverseLimit) :
    (A).projection (OrderDual.toDual I) (rayLimitNorm K L U V h x) =
      rayClassNorm hc ((Z).projection (OrderDual.toDual J) x) := by
  obtain ⟨y, rfl⟩ := (modulusRayLimitEquiv L V).surjective x
  rw [rayLimitNorm_modulusRayLimitEquiv, projection_modulusRayLimitEquiv,
    projection_modulusRayLimitEquiv,
    projection_modulusLimitNorm_of_compatible K L U V h I J hc]
  exact modulusRayEquiv_modulusNorm K L I.val J.val hc _

/-- The explicit ramification bound always gives a compatible level. -/
theorem projection_rayLimitNorm (I : D) (x : (Z).inverseLimit) :
    (A).projection (OrderDual.toDual I) (rayLimitNorm K L U V h x) =
      rayClassNorm (boundaryNormIdeal_compatible K L U V h I)
        ((Z).projection (OrderDual.toDual (boundaryNormIdeal K L U V h I)) x) :=
  projection_rayLimitNorm_of_compatible K L U V h I _ _ x

theorem rayLimitNorm_reduction (a : B) :
    rayLimitNorm K L U V h (modulusRayLimitEquiv L V (modulusLimitReduction L V a)) =
      modulusRayLimitEquiv K U (modulusLimitReduction K U (classNorm K L U V h a)) := by
  rw [rayLimitNorm_modulusRayLimitEquiv, modulusLimitNorm_reduction]

theorem rayLimitNorm_henselianReduction (a : henselianClasses L V) :
    rayLimitNorm K L U V h
      (modulusRayLimitEquiv L V (henselianModulusLimitReduction L V a)) =
    modulusRayLimitEquiv K U (henselianModulusLimitReduction K U
      (henselianNorm K L U V h a)) :=
  rayLimitNorm_reduction K L U V h a.val

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
