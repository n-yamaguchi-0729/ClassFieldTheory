/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Interpolation in an affine space -/

public section

universe u

namespace AlgebraicGeometry.ProjSpace

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

/-- For a polynomial algebra, two evaluations lift simultaneously to
an evaluation with polynomial coefficients, specializing at zero and one. -/
theorem exists_line_of_polynomialEquiv {ι : Type*} (e : MvPolynomial ι k ≃ₐ[k] A)
    (a b : A →ₐ[k] k) :
    ∃ c : A →ₐ[k] Polynomial k,
      (Polynomial.aeval (0 : k)).comp c = a ∧ (Polynomial.aeval (1 : k)).comp c = b := by
  let t (i : ι) := Polynomial.C (a (e (MvPolynomial.X i))) * (1 - Polynomial.X) +
    Polynomial.C (b (e (MvPolynomial.X i))) * Polynomial.X
  let c := (MvPolynomial.aeval (R := k) t).comp e.symm.toAlgHom
  have h (i : ι) : c (e (MvPolynomial.X i)) = t i := by
    unfold c
    rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
      AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X]
  refine ⟨c, ?_, ?_⟩
  · suffices he : ((Polynomial.aeval (0 : k)).comp c).comp e.toAlgHom = a.comp e.toAlgHom by
      apply AlgHom.ext
      intro x
      obtain ⟨y, rfl⟩ := e.surjective x
      exact DFunLike.congr_fun he y
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, h, t, map_add, map_mul,
      map_sub, map_one, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self_apply,
      sub_zero, mul_one, mul_zero, add_zero]
  · suffices he : ((Polynomial.aeval (1 : k)).comp c).comp e.toAlgHom = b.comp e.toAlgHom by
      apply AlgHom.ext
      intro x
      obtain ⟨y, rfl⟩ := e.surjective x
      exact DFunLike.congr_fun he y
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, h, t, map_add, map_mul,
      map_sub, map_one, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self_apply,
      sub_self, mul_one, mul_zero, zero_add]

end AlgebraicGeometry.ProjSpace
