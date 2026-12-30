/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Norm.Basic

/-! # A rank-one congruence for algebra norms

If multiplication by an element has rank-one form modulo an extended
ideal, the norm of one plus that element can be evaluated by the
matrix determinant lemma. This applies to a separated factor of a
finite algebra which becomes a copy of the base modulo the ideal. -/

@[expose] public section

noncomputable section

universe u

open scoped nonZeroDivisors
open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.BranchNorm

open Matrix Module Algebra

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (J : Ideal R) {ι : Type u} (b : Basis ι R S)

theorem repr_mem_of_mem_map (i : ι) {z : S} (hz : z ∈ J.map (algebraMap R S)) :
    b.repr z i ∈ J := by
  have h : z ∈ J • (⊤ : Submodule R S) := by
    rw [Ideal.smul_top_eq_map]
    exact hz
  refine Submodule.smul_induction_on h ?_ ?_
  · intro a ha s _
    rw [map_smul, _root_.smul_apply, smul_eq_mul]
    exact J.mul_mem_right _ ha
  · intro x y hx hy
    rw [map_add, _root_.add_apply]
    exact J.add_mem hx hy

variable [Fintype ι]

theorem norm_one_add_congr (v : S) (r : ι → R)
    (h : ∀ j, v * b j - r j • v ∈ J.map (algebraMap R S)) :
    norm R (1 + v) - (1 + ∑ j, r j * b.repr v j) ∈ J := by
  classical
  let u : ι → R := fun i => b.repr v i
  let A := replicateCol Unit u * replicateRow Unit r
  let f := Ideal.Quotient.mk J
  have m : (leftMulMatrix b v).map f = A.map f := by
    ext i j
    rw [Matrix.map_apply, leftMulMatrix_eq_repr_mul, Matrix.map_apply]
    have e := repr_mem_of_mem_map J b i (h j)
    rw [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul] at e
    refine (Ideal.Quotient.eq.mpr e).trans ?_
    apply congrArg f
    rw [show A = replicateCol Unit u * replicateRow Unit r from rfl, Matrix.mul_apply,
      Fintype.sum_unique, replicateCol_apply, replicateRow_apply]
    exact mul_comm _ _
  have d : det (1 + A) = 1 + ∑ j, r j * b.repr v j :=
    det_one_add_replicateCol_mul_replicateRow (ι := Unit) u r
  apply Ideal.Quotient.eq.mp
  rw [norm_eq_matrix_det b, ← d, RingHom.map_det, RingHom.map_det, map_add, map_one,
    map_add, map_add]
  exact congrArg Matrix.det (congrArg ((Ideal.Quotient.mk J).mapMatrix (1 : Matrix ι ι R) + ·) m)

end AlgebraicGeometry.RingMilnor.BranchNorm
