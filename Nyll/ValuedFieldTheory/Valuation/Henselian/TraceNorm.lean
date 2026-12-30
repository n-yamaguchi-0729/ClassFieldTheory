/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Valuation.Henselian.DerivativeBound
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # A trace bound for the image of the norm

For a finite free commutative algebra over a Henselian pair, the square
of any trace times the Henselian ideal gives an explicit congruence
subgroup of norms. This also applies to products of local algebras.
-/

@[expose] public section

noncomputable section

namespace ValuationTheory

open Polynomial

variable (R : Type*) [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
    [Module.Free R S] [Module.Finite R S]

open Classical in
/-- The polynomial giving the determinant norm along the line `1 + X b`. -/
def normLinePolynomial (b : S) : R[X] :=
  Matrix.det (1 + (X : R[X]) • (Algebra.leftMulMatrix (Module.Free.chooseBasis R S) b).map C)

theorem eval_normLinePolynomial (b : S) (x : R) :
    (normLinePolynomial R b).eval x = Algebra.norm R (1 + x • b) := by
  classical
  rw [normLinePolynomial, ← coe_evalRingHom, RingHom.map_det,
    Algebra.norm_eq_matrix_det (Module.Free.chooseBasis R S), map_add, map_one,
    map_add, map_one, map_smul (Algebra.leftMulMatrix (Module.Free.chooseBasis R S))]
  congr 2
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    coe_evalRingHom, eval_mul, eval_X, eval_C]

theorem eval_zero_normLinePolynomial (b : S) :
    (normLinePolynomial R b).eval 0 = 1 := by
  rw [eval_normLinePolynomial, zero_smul, add_zero, map_one]

/-- The derivative at the identity in direction `b` is the algebra trace of `b`. -/
theorem derivative_normLinePolynomial (b : S) :
    (normLinePolynomial R b).derivative.eval 0 = Algebra.trace R S b := by
  classical
  rw [normLinePolynomial, Matrix.derivative_det_one_add_X_smul,
    Algebra.trace_eq_matrix_trace (Module.Free.chooseBasis R S)]

/-- A unit determinant makes left multiplication surjective, hence the
element with that norm is a unit. -/
theorem isUnit_of_norm_isUnit {b : S} (h : IsUnit (Algebra.norm R b)) : IsUnit b := by
  rw [Algebra.norm_apply] at h
  obtain ⟨x, hx⟩ := (LinearMap.equivOfIsUnitDet h).surjective 1
  rw [LinearMap.equivOfIsUnitDet_apply] at hx
  exact isUnit_iff_exists_inv.mpr ⟨x, hx⟩

variable {R} {I : Ideal R} [HenselianRing R I]

/-- The trace-square neighbourhood of one is attained on the line `1 + I b`. -/
theorem exists_norm_one_add_smul_of_sub_mem (b : S) {u : R}
    (hu : u - 1 ∈ Ideal.span {Algebra.trace R S b ^ 2} * I) :
    ∃ x ∈ I, Algebra.norm R (1 + x • b) = u := by
  have h : u - (normLinePolynomial R b).eval 0 ∈
      Ideal.span {(normLinePolynomial R b).derivative.eval 0 ^ 2} * I := by
    rwa [eval_zero_normLinePolynomial, derivative_normLinePolynomial]
  obtain ⟨x, hx, he⟩ := exists_eval_eq_of_sub_mem_derivative_sq _ _ h
  rw [sub_zero] at hx
  rw [eval_normLinePolynomial] at he
  exact ⟨x, hx, he⟩

/-- A sufficiently deep principal unit is the norm of a unit congruent to one
modulo the extended ideal. -/
theorem exists_unit_norm_of_sub_one_mem_trace_sq (b : S) (u : Rˣ)
    (hu : (u : R) - 1 ∈ Ideal.span {Algebra.trace R S b ^ 2} * I) :
    ∃ v : Sˣ, (v : S) - 1 ∈ I.map (algebraMap R S) ∧ Units.map (Algebra.norm R) v = u := by
  obtain ⟨x, hx, he⟩ := exists_norm_one_add_smul_of_sub_mem b hu
  have hv : IsUnit (1 + x • b) := isUnit_of_norm_isUnit R (he.symm ▸ u.isUnit)
  refine ⟨hv.unit, ?_, Units.ext he⟩
  rw [hv.unit_spec, add_sub_cancel_left, Algebra.smul_def]
  exact Ideal.mul_mem_right b _ (Ideal.mem_map_of_mem _ hx)

end ValuationTheory
