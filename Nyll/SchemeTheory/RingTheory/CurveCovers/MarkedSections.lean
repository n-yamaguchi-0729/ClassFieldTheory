/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.WeightedDegree
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Polynomial.Roots

/-! # A uniform number of markings separates the sections

Use one point above each of several distinct scalars. The norm of a section
vanishing at all the points has too many roots for its degree.
-/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k S T F : Type*} [Field k] [CommRing S] [CommRing T] [Field F]
  [Algebra k S] [Algebra k T] [Algebra k F] [Algebra k[X] S] [Algebra k[X] T]
  [IsScalarTower k k[X] S] [IsScalarTower k k[X] T]

namespace AffinePair

variable {P : AffinePair k S T F} {ι : Type*}

open Matrix

private lemma dvd_norm {R : Type*} [CommRing R] [Algebra R S] [Finite ι]
    (b : Module.Basis ι R S) (x : S) : x ∣ algebraMap R S (norm R x) := by
  classical
  let := Fintype.ofFinite ι
  let M := leftMulMatrix b x
  let y := b.equivFun.symm (M.adjugate *ᵥ b.equivFun 1)
  have hy : M *ᵥ b.equivFun y = b.equivFun (x * y) := leftMulMatrix_mulVec_repr b x y
  refine ⟨y, b.equivFun.injective ?_⟩
  rw [← hy, show b.equivFun y = _ from b.equivFun.apply_symm_apply _,
    mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Algebra.algebraMap_eq_smul_one,
    map_smul, norm_eq_matrix_det b]

private lemma det_degree [Fintype ι] [DecidableEq ι] (M : Matrix ι ι k[X]) (n : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ n) :
    M.det.natDegree ≤ Fintype.card ι * n := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro g _
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  simpa using Finset.sum_le_card_nsmul Finset.univ
    (fun i ↦ (M (g i) i).natDegree) n (fun i _ ↦ h _ _)

/-- Norm degree bound obtained from the matrix of multiplication. -/
lemma Reduced.norm_degree [Fintype ι] (B : P.Reduced ι) {W : ℕ}
    (hw : ∀ i, B.w i ≤ W) {n : ℕ} {x : S} (hx : x ∈ P.sections n) :
    (norm k[X] x).natDegree ≤ Fintype.card ι * (n + W) := by
  classical
  rw [norm_eq_matrix_det B.b]
  apply det_degree
  intro i j
  rw [leftMulMatrix_eq_repr_mul]
  by_cases he : B.b.repr (x * B.b j) i = 0
  · simp only [he, natDegree_zero, zero_le]
  · have h := B.weighted_degree (sections_mul hx (B.bound j)) i he
    have := hw j
    omega

/-- A section with bounded pole is determined by one marking above each of
sufficiently many distinct values of the parameter. -/
theorem Reduced.marked_zero [Fintype ι] [IsDomain S] (B : P.Reduced ι)
    {W : ℕ} (hw : ∀ i, B.w i ≤ W) {J : Type*} [Fintype J] (m : J → S →ₐ[k] k)
    (hm : Function.Injective fun j ↦ m j (algebraMap k[X] S X))
    {n : ℕ} (hj : Fintype.card ι * (n + W) < Fintype.card J)
    {x : S} (hx : x ∈ P.sections n) (hz : ∀ j, m j x = 0) : x = 0 := by
  apply (norm_eq_zero_iff_of_basis B.b).mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hm _
    ((B.norm_degree hw hx).trans_lt hj)
  intro j
  have he : (m j).comp (IsScalarTower.toAlgHom k k[X] S) =
      aeval (m j (algebraMap k[X] S X)) := by ext; rw [aeval_X]; rfl
  obtain ⟨y, hy⟩ := dvd_norm B.b x
  rw [← coe_aeval_eq_eval, ← he, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
    hy, map_mul, hz, zero_mul]

end AffinePair

end Algebra.CurveCovers
