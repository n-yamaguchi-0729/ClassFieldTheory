/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusTransition

/-! # Discrete topology of the arithmetic divisor class groups with modulus

We give each finite level the discrete topology. The topology is scoped
to the arithmetic presentation so that an auxiliary topology on the
number field does not determine the topology of the divisor group.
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

scoped instance modulusClassesTopology : TopologicalSpace (ModulusClasses K I) := ⊥

scoped instance modulusClassesDiscrete : DiscreteTopology (ModulusClasses K I) := ⟨rfl⟩

instance modulusClassesFinite : Finite (ModulusClasses K I) :=
  Finite.of_injective (modulusRayEquiv K I) (modulusRayEquiv K I).injective

/-- The divisor class comparison respects the discrete topology of the finite level. -/
def modulusRayContinuousEquiv : ModulusClasses K I ≃ₜ* RayClass.RayClassGroup (rayModulus K I) := by
  letI := QuotientGroup.discreteTopology (isOpen_congruenceSubgroup (rayModulus K I))
  exact { modulusRayEquiv K I with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

@[simp]
theorem modulusRayContinuousEquiv_apply (a : ModulusClasses K I) :
    modulusRayContinuousEquiv K I a = modulusRayEquiv K I a := rfl

@[simp]
theorem modulusRayContinuousEquiv_symm_apply (a : RayClass.RayClassGroup (rayModulus K I)) :
    (modulusRayContinuousEquiv K I).symm a = (modulusRayEquiv K I).symm a := rfl

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
