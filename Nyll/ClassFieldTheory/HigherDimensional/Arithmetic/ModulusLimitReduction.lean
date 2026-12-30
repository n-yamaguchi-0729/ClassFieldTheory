/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLimitCone
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormComparison

/-! # Simultaneous reduction at all finite boundary ideals

The complete class group and the abelianized fundamental group both map
onto the limit. Henselian classes map densely. These assertions allow
real infinite places.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open ProCGroups.InverseSystems

section Reductions

variable (U : Set (HeightOneSpectrum (𝓞 K)))

local notation "B" => BoundaryIdeal K U

/-- Reduction of a class at every finite boundary ideal at once. -/
def modulusLimitReduction : Classes K U →ₜ* (modulusSystem K U).inverseLimit :=
  (modulusSystem K U).groupLift (fun i =>
    modulusReduction K U (OrderDual.ofDual i).val
      (OrderDual.ofDual i).property.1 (OrderDual.ofDual i).property.2) (by
        intro i j h
        exact funext (mapModulusClasses_reduction K U (OrderDual.ofDual j).val
          (OrderDual.ofDual j).property.1 (OrderDual.ofDual j).property.2 h
          (OrderDual.ofDual i).property.1 (OrderDual.ofDual i).property.2))

@[simp]
theorem projection_modulusLimitReduction (I : B) (a : Classes K U) :
    (modulusSystem K U).projection (OrderDual.toDual I) (modulusLimitReduction K U a) =
      modulusReduction K U I.val I.property.1 I.property.2 a := rfl

/-- The simultaneous finite reductions on henselian classes. -/
def henselianModulusLimitReduction :
    henselianClasses K U →ₜ* (modulusSystem K U).inverseLimit where
  toMonoidHom := (modulusLimitReduction K U).toMonoidHom.comp (henselianClasses K U).subtype
  continuous_toFun := (modulusLimitReduction K U).continuous.comp continuous_subtypeVal

@[simp]
theorem projection_henselianModulusLimitReduction (I : B) (a : henselianClasses K U) :
    (modulusSystem K U).projection (OrderDual.toDual I) (henselianModulusLimitReduction K U a) =
      henselianModulusReduction K U I.val I.property.1 I.property.2 a := rfl

end Reductions

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [IsIntegral X]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    {L : Type u} [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ X)

local notation "U" => places K (Set.range j)
local notation "C" => Classes K U
local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => curveReciprocity K j z
local notation "B" => BoundaryIdeal K U

/-- The simultaneous quotient of the abelianized fundamental group. -/
def fundamentalModulusLimit : Π →ₜ* (modulusSystem K U).inverseLimit :=
  (modulusSystem K U).groupLift
    (fun i => fundamentalModulusReduction K j z (OrderDual.ofDual i))
    (compatible_fundamentalModulusReduction K j z)

@[simp]
theorem projection_fundamentalModulusLimit (I : B) (g : Π) :
    (modulusSystem K U).projection (OrderDual.toDual I) (fundamentalModulusLimit K j z g) =
      fundamentalModulusReduction K j z I g := rfl

@[simp]
theorem fundamentalModulusLimit_curveReciprocity (a : C) :
    fundamentalModulusLimit K j z (ρ a) = modulusLimitReduction K U a :=
  (modulusSystem K U).ext fun i =>
    fundamentalModulusReduction_curveReciprocity K j z (OrderDual.ofDual i) a

theorem surjective_fundamentalModulusLimit : Function.Surjective (fundamentalModulusLimit K j z) :=
  (modulusSystem K U).surjective_inverseLimitLift
    (fun i => fundamentalModulusReduction K j z (OrderDual.ofDual i))
    (fun i => (fundamentalModulusReduction K j z (OrderDual.ofDual i)).continuous)
    (compatible_fundamentalModulusReduction K j z)
    (fun i => surjective_fundamentalModulusReduction K j z (OrderDual.ofDual i)) directed_id

theorem isQuotientMap_fundamentalModulusLimit : IsQuotientMap (fundamentalModulusLimit K j z) := by
  have hc : Continuous (fundamentalModulusLimit K j z) := (fundamentalModulusLimit K j z).continuous
  exact hc.isClosedMap.isQuotientMap hc (surjective_fundamentalModulusLimit K j z)

include z in
theorem isQuotientMap_modulusLimitReduction : IsQuotientMap (modulusLimitReduction K U) := by
  have he : fundamentalModulusLimit K j z ∘ ρ = modulusLimitReduction K U :=
    funext (fundamentalModulusLimit_curveReciprocity K j z)
  rw [← he]
  exact (isQuotientMap_fundamentalModulusLimit K j z).comp (isQuotientMap_curveReciprocity K j z)

include z in
theorem denseRange_henselianModulusLimitReduction :
    DenseRange (henselianModulusLimitReduction K U) :=
  (isQuotientMap_modulusLimitReduction K j z).surjective.denseRange.comp
    (dense_henselianClasses K U (finite_missing_places K j)).denseRange_subtypeVal
    (modulusLimitReduction K U).continuous

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
