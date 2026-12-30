/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.Diagonal
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.Separable

/-! # Clearing the diagonal of a generically separable finite map -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open scoped _root_.TensorProduct
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

private lemma divided (x : S) (P : R[X]) (hp : aeval x P = 0) :
    ∃ e : S ⊗[R] S, TensorProduct.lmul' R e = aeval x (derivative P) ∧
      (1 ⊗ₜ[R] x) * e = (x ⊗ₜ[R] 1) * e := by
  have hd : X - C x ∣ P.map (algebraMap R S) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def, hp]
  obtain ⟨Q, hQ⟩ := hd
  let f : S →ₐ[R] S ⊗[R] S := TensorProduct.includeRight
  refine ⟨aeval (f x) Q, ?_, ?_⟩
  · change TensorProduct.lmul'' R (aeval (f x) Q) = _
    rw [← aeval_algHom_apply]
    conv_rhs => rw [← aeval_map_algebraMap S, ← derivative_map, hQ]
    rw [derivative_mul, derivative_X_sub_C]
    have he : TensorProduct.lmul'' R (f x) = x :=
      (TensorProduct.lmul'_apply_tmul 1 x).trans (one_mul _)
    rw [he]
    simp only [coe_aeval_eq_eval, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self,
        zero_mul, add_zero]
  · have he := congrArg (aeval (f x)) hQ
    rw [aeval_map_algebraMap, aeval_algHom_apply, hp, map_zero, map_mul, map_sub,
      aeval_X, aeval_C, TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
      sub_mul] at he
    exact sub_eq_zero.mp he.symm

private lemma of_derivatives [Nontrivial R] [IsDomain S] [Module.Finite R S]
    (h : ∀ x : S, aeval x (derivative (minpoly R x)) ≠ 0) :
    ∃ d : R, d ≠ 0 ∧ HasDiagonal R S d := by
  classical
  choose e he he' using fun x : S ↦ divided x (minpoly R x) (minpoly.aeval R x)
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := S)
  let z := ∏ x ∈ t, e x
  have hz : TensorProduct.lmul' R z ≠ 0 := by
    rw [show z = ∏ x ∈ t, e x from rfl, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun x _ ↦ (he x).symm ▸ h x
  have hall (s : S) : (1 ⊗ₜ[R] s) * z = (s ⊗ₜ[R] 1) * z := by
    have hs : s ∈ Submodule.span R (↑t : Set S) := by rw [ht]; trivial
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem e (show x ∈ t from hx)
      change z = e x * w at hw
      rw [hw, ← mul_assoc, he', mul_assoc]
    | zero => simp only [TensorProduct.tmul_zero, zero_mul, TensorProduct.zero_tmul]
    | add _ _ _ _ ha hb => rw [TensorProduct.tmul_add, TensorProduct.add_tmul,
        add_mul, add_mul, ha, hb]
    | smul r x _ hx =>
      rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_mul_assoc,
        smul_mul_assoc, hx]
  obtain ⟨d, hd, y, hy⟩ := (Algebra.IsIntegral.isIntegral (R := R) _).isAlgebraic.exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero hz)
  refine ⟨d, hd, z * (y ⊗ₜ[R] 1), ?_, fun s ↦ ?_⟩
  · rw [map_mul, TensorProduct.lmul'_apply_tmul, mul_one, hy]
  · rw [← mul_assoc, hall, mul_assoc]

/-- A common denominator exists for the diagonal if the finite map to the
normal base is generically separable. -/
theorem exists_diagonal (R S K L : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra R L]
    [Algebra K L] [Algebra S L] [IsScalarTower R K L] [IsScalarTower R S L]
    [Algebra.IsSeparable K L] : ∃ d : R, d ≠ 0 ∧ HasDiagonal R S d := by
  apply of_derivatives
  intro x hx
  have h : (minpoly K (algebraMap S L x)).Separable :=
    Algebra.IsSeparable.isSeparable K _
  apply h.aeval_derivative_ne_zero (minpoly.aeval K (algebraMap S L x))
  rw [minpoly.isIntegrallyClosed_eq_field_fractions K L (Algebra.IsIntegral.isIntegral (R := R) x),
    derivative_map, aeval_map_algebraMap, aeval_algebraMap_apply, hx, map_zero]

end Algebra.CurveCovers
