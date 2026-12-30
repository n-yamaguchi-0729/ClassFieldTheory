/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.DivisorArtin

/-! # Density of divisor classes in the unramified Galois quotient -/

public section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [HasPrincipalDivisors k K]
variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K]

/-- Every unramified ray class is a divisor class, so their Artin symbols
are dense in the unramified quotient. -/
theorem denseRange_divisorArtin :
    DenseRange (fun d : Divisor k K ↦
      rayClassAbsoluteArtin (0 : Modulus k K) (ofDivisor (Multiplicative.ofAdd d))) := by
  refine Dense.mono ?_ (rayClassAbsoluteArtin_denseRange (0 : Modulus k K))
  rintro _ ⟨x, rfl⟩
  obtain ⟨D, rfl⟩ := ofDivisor_surjective x
  exact ⟨D.toAdd, rfl⟩

end FunctionField.RayClass
