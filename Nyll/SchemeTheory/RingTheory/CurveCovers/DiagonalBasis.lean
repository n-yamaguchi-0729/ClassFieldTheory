/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.Diagonal
public import Mathlib.RingTheory.Algebraic.Integral

/-! # Coordinates of a diagonal in a finite free domain -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open scoped _root_.TensorProduct

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype ι]
  (b : Module.Basis ι R S)

private def project (i : ι) : S ⊗[R] S →ₗ[R] S :=
  (_root_.TensorProduct.rid R S).toLinearMap.comp ((b.coord i).lTensor S)

omit [Fintype ι] in
private lemma project_tmul (i : ι) (x y : S) :
    project b i (x ⊗ₜ[R] y) = b.repr y i • x := by
  simp only [project, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearMap.lTensor_tmul, Module.Basis.coord_apply, _root_.TensorProduct.rid_tmul]

private lemma expand (z : S ⊗[R] S) :
    z = ∑ i, project b i z ⊗ₜ[R] b i := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [project_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, b.sum_repr]
  | add _ _ hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hx hy

/-- Multiplication in the basis and its transpose are intertwined by the
coordinates of the separability element. -/
lemma HasDiagonal.coordinates {d : R} (h : HasDiagonal R S d) :
    ∃ c : ι → S, (∑ j, c j * b j) = algebraMap R S d ∧
      ∀ s i, s * c i = ∑ j, b.repr (s * b j) i • c j := by
  classical
  obtain ⟨e, he, he'⟩ := h
  refine ⟨fun i ↦ project b i e, ?_, fun s i ↦ ?_⟩
  · rw [expand b e, map_sum] at he
    simpa only [TensorProduct.lmul'_apply_tmul] using he
  · have eq := congrArg (project b i) (he' s).symm
    have lhs (z : S ⊗[R] S) : project b i ((s ⊗ₜ[R] 1) * z) = s * project b i z := by
      induction z using TensorProduct.inductionOn with
      | tmul x y => rw [TensorProduct.tmul_mul_tmul, one_mul, project_tmul, project_tmul,
          mul_smul_comm]
      | add _ _ hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    rw [lhs] at eq
    refine eq.trans ?_
    conv_lhs => rw [expand b e]
    simp only [Finset.mul_sum, map_sum, TensorProduct.tmul_mul_tmul, one_mul, project_tmul]

/-- No coordinate of a nonzero diagonal vanishes. The proof uses that every
nonzero principal ideal of the finite domain meets the scalar ring. -/
lemma HasDiagonal.coordinates_ne_zero [IsDomain R] [IsDomain S] [Module.Finite R S]
    [FaithfulSMul R S] {d : R} (h : HasDiagonal R S d) (hd : d ≠ 0) :
    ∃ c : ι → S, (∀ i, c i ≠ 0) ∧ (∑ j, c j * b j) = algebraMap R S d ∧
      ∀ s i, s * c i = ∑ j, b.repr (s * b j) i • c j := by
  obtain ⟨c, hc, hc'⟩ := h.coordinates b
  refine ⟨c, ?_, hc, hc'⟩
  intro i hi
  have hz (j : ι) : (∑ l, b.repr (c l) j • b l) = 0 := by
    let x := ∑ l, b.repr (c l) j • b l
    have hz' (s : S) : b.repr (s * x) i = 0 := by
      have eq := congrArg (b.coord j) (hc' s i)
      rw [hi, mul_zero, map_zero, map_sum] at eq
      change b.coord i (s * x) = 0
      refine Eq.trans ?_ eq.symm
      rw [show x = _ from rfl, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      rfl
    by_contra hn
    obtain ⟨r, hr, y, hy⟩ :=
      (Algebra.IsIntegral.isIntegral (R := R) x).isAlgebraic.exists_ne_zero_dvd
        (mem_nonZeroDivisors_of_ne_zero hn)
    have eq := hz' (b i * y)
    rw [mul_assoc, mul_comm y, ← hy, mul_comm, ← Algebra.smul_def, map_smul, smul_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at eq
    exact hr eq
  have hc0 (l : ι) : c l = 0 := by
    classical
    apply b.repr.injective
    ext j
    simpa [map_sum, map_smul, Module.Basis.repr_self, smul_apply,
      Finsupp.single_apply] using congrArg (b.coord l) (hz j)
  apply hd
  apply FaithfulSMul.algebraMap_injective R S
  rw [← hc]
  simp only [hc0, zero_mul, Finset.sum_const_zero, map_zero]

end Algebra.CurveCovers
