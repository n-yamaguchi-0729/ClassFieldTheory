/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.UnramifiedPicard
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorFrobeniusDetection

/-! # Absolute Artin images of divisors -/

public section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [HasPrincipalDivisors k K]
variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K]

/-- The ray image is dense for every modulus, even with the degree part retained. -/
theorem rayClassAbsoluteArtin_denseRange (m : Modulus k K) :
    DenseRange (rayClassAbsoluteArtin m) := by
  apply DenseRange.of_comp (g := QuotientGroup.mk' (rayClassSubgroup m))
  exact (QuotientGroup.mk'_surjective (artinRaySubgroup m)).denseRange.comp
    (absoluteArtin_denseRange k K) QuotientGroup.continuous_mk

/-- A single prime divisor has arithmetic Frobenius as its unramified Artin image. -/
theorem rayClassAbsoluteArtin_ofDivisor_single (v : Place k K) :
    rayClassAbsoluteArtin (0 : Modulus k K) (ofDivisor (Multiplicative.ofAdd
      (Finsupp.single v 1))) = arithmeticRayFrobenius 0 v rfl := by
  obtain ⟨a, ha⟩ := IdeleGroup.divisor_surjective (k := k) (K := K)
    (Multiplicative.ofAdd (Finsupp.single v 1))
  have h : (IdeleGroup.localOrder v (a v)).toAdd = 1 := by
    rw [← IdeleGroup.divisor_apply a v, ha, toAdd_ofAdd, Finsupp.single_eq_same]
  have hπ := IdeleGroup.divisor_placeIdele v (a v)
  rw [h] at hπ
  rw [← hπ, ofDivisor_idele, rayClassAbsoluteArtin_mk,
    arithmeticRayFrobenius_eq_artin_of_order_one 0 v rfl (a v) h]

end FunctionField.RayClass
