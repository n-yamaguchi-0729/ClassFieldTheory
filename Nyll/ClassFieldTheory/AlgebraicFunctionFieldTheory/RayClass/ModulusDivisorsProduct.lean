/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ModulusDivisorsRay
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayProduct

/-! # Comparison with the direct sum of completed local quotients

The coordinatewise completion map preserves principal functions and
the quotient map to the full ray class group.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (m : Modulus k K)

/-- The direct sum of local classes using rational functions agrees with
the restricted product of the completed local factors. -/
def modulusRestrictedProductEquiv : modulusDivisors m ≃* RayRestrictedProduct m :=
  (modulusDivisorsOfIdeles m).symm.trans (rayLocalRestrictedProductEquiv m)

@[simp]
theorem modulusRestrictedProductEquiv_divisor (a : IdeleGroup k K) :
    modulusRestrictedProductEquiv m (modulusDivisor m a) = ideleToRayRestrictedProduct m a := by
  change rayLocalRestrictedProductEquiv m ((modulusDivisorsOfIdeles m).symm
    (modulusDivisorsOfIdeles m (QuotientGroup.mk a))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- The direct sum comparison is componentwise completion. -/
theorem modulusRestrictedProductEquiv_apply (a : modulusDivisors m) (v : Place k K) :
    modulusRestrictedProductEquiv m a v = localCompletedEquiv m v (a.val v) := by
  obtain ⟨x, rfl⟩ := modulusDivisor_surjective m a
  rw [modulusRestrictedProductEquiv_divisor]
  exact (localCompletedEquiv_localSymbol m v (x v)).symm

@[simp]
theorem modulusRestrictedProductEquiv_symm_apply (a : RayRestrictedProduct m) (v : Place k K) :
    modulusAt m v ((modulusRestrictedProductEquiv m).symm a) =
      (localCompletedEquiv m v).symm (a v) := by
  apply (localCompletedEquiv m v).injective
  rw [MulEquiv.apply_symm_apply]
  change localCompletedEquiv m v (((modulusRestrictedProductEquiv m).symm a).val v) = _
  rw [← modulusRestrictedProductEquiv_apply, MulEquiv.apply_symm_apply]

variable [HasPrincipalDivisors k K]

@[simp]
theorem modulusRestrictedProductEquiv_diag (x : Kˣ) :
    modulusRestrictedProductEquiv m (diag m x) = principalToRayRestrictedProduct m x := by
  rw [← modulusDivisor_principal, modulusRestrictedProductEquiv_divisor]
  rfl

theorem diag_injective [∀ v : Place k K, v.FiniteResidue] (hm : m ≠ 0) :
    Function.Injective (diag m) := by
  intro x y h
  apply principalToRayRestrictedProduct_injective m hm
  rw [← modulusRestrictedProductEquiv_diag, ← modulusRestrictedProductEquiv_diag, h]

theorem modulusRayEquiv_restrictedProduct (a : modulusDivisors m) :
    modulusRayEquiv m (QuotientGroup.mk a) =
      restrictedProductToRayClass m (modulusRestrictedProductEquiv m a) := by
  obtain ⟨x, rfl⟩ := modulusDivisor_surjective m a
  rw [modulusRayEquiv_mk, modulusRestrictedProductEquiv_divisor]
  change _ = localToRayClass m ((rayLocalRestrictedProductEquiv m).symm
    (rayLocalRestrictedProductEquiv m (QuotientGroup.mk x)))
  rw [MulEquiv.symm_apply_apply]
  rfl

end FunctionField.RayClass
