/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ModulusDivisorsDegree
import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-! # Topology of divisor classes with modulus

A fixed level is discrete. Over a finite constant field its degree-zero
subgroup is finite, while the full group still records integral degrees.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve Topology

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [HasPrincipalDivisors k K]
    (m : Modulus k K)

scoped instance modulusClassesTopology : TopologicalSpace (ModulusClasses m) := ⊥

scoped instance modulusClassesDiscrete : DiscreteTopology (ModulusClasses m) := ⟨rfl⟩

variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K]

/-- Finiteness holds for degree-zero classes at each modulus. -/
theorem finite_modulusDegreeZero : Finite (modulusDegree m).ker := by
  have := finite_degreeZero m
  exact Finite.of_injective (modulusDegreeZeroEquiv m) (modulusDegreeZeroEquiv m).injective

/-- The divisor presentation recovers the quotient topology on the ray group. -/
def modulusRayContinuousEquiv : ModulusClasses m ≃ₜ* RayClassGroup m := by
  letI := QuotientGroup.discreteTopology (isOpen_rayClassSubgroup m)
  exact { modulusRayEquiv m with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

@[simp]
theorem modulusRayContinuousEquiv_apply (x : ModulusClasses m) :
    modulusRayContinuousEquiv m x = modulusRayEquiv m x := rfl

@[simp]
theorem modulusRayContinuousEquiv_symm_apply (x : RayClassGroup m) :
    (modulusRayContinuousEquiv m).symm x = (modulusRayEquiv m).symm x := rfl

theorem continuous_toModulusClasses : Continuous (toModulusClasses m) := by
  apply ProCGroups.MonoidHom.continuous_of_isOpen_ker_to_discrete
  rw [toModulusClasses_ker]
  exact Subgroup.isOpen_mono le_sup_left (isOpen_congruenceSubgroup m)

theorem isQuotientMap_toModulusClasses : IsQuotientMap (toModulusClasses m) :=
  (show IsOpenMap (toModulusClasses m) from fun _ _ => isOpen_discrete _).isQuotientMap
    (continuous_toModulusClasses m) (toModulusClasses_surjective m)

end FunctionField.RayClass
