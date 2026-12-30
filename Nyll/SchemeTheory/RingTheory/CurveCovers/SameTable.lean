/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.ChartTable
public import Mathlib.Algebra.Algebra.Equiv

/-! # The coefficient table determines the algebra over the fixed base -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k I ι : Type*} [Field k] {S : I → Type*} [∀ i, CommRing (S i)]
  [∀ i, Algebra k (S i)] [∀ i, Algebra k[X] (S i)] [∀ i, IsScalarTower k k[X] (S i)]
variable {b : ∀ i, Module.Basis ι k[X] (S i)} {R : Subalgebra k (I → k)}

variable {A : Type*} [CommRing A] [Algebra k A] [Algebra k[X] A]
  [∀ i, Algebra A (S i)] [∀ i, IsScalarTower k A (S i)] [∀ i, IsScalarTower k[X] A (S i)]

/-- Equality on all coefficients of the table induces a base algebra
isomorphism of the corresponding covers. -/
theorem equiv_of_same_table [Finite ι] {s : Set A} (hs : Submodule.span k[X] s = ⊤)
    (hr : table b s ⊆ R) {i j : I} (he : point R i = point R j) :
    Nonempty (S i ≃ₐ[A] S j) := by
  classical
  let := Fintype.ofFinite ι
  let f := (b i).repr.trans (b j).repr.symm
  have h (x : ∀ a, S a) (hx : x ∈ inputs b s) : f (x i) = x j := by
    have hcoord : (b i).repr (x i) = (b j).repr (x j) := by
      ext l n
      let a := fun z ↦ (polyBasis b z).repr (x z) (n, l)
      have ha : a ∈ table b s := Set.mem_iUnion₂.mpr ⟨x, hx, (n, l), rfl⟩
      have he' : a i = a j := AlgHom.congr_fun he ⟨a, hr ha⟩
      simpa only [a, polyBasis_repr] using he'
    simp only [LinearEquiv.trans_apply, hcoord, LinearEquiv.symm_apply_apply, f]
  have hv (l : ι) : f (b i l) = b j l := by
      simp only [LinearEquiv.trans_apply, Module.Basis.repr_self, Module.Basis.repr_symm_apply,
        Finsupp.linearCombination_single, one_smul, f]
  have hm (x y : S i) : f (x * y) = f x * f y := by
    rw [← (b i).sum_repr x, ← (b i).sum_repr y, Finset.sum_mul, map_sum, map_sum f,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, map_sum, map_sum f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have he : f (b i l * b i q) = b j l * b j q :=
      h (column b l * column b q) (.inl ⟨(l, q), rfl⟩)
    rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, he, map_smul, map_smul,
      hv, hv, smul_mul_assoc, mul_smul_comm]
  have ha (a : A) : f (algebraMap A (S i) a) = algebraMap A (S j) a := by
    have ha : a ∈ Submodule.span k[X] s := by rw [hs]; trivial
    induction ha using Submodule.span_induction with
    | mem a h' => exact h (fromBase (k := k) S a) (.inr ⟨a, h', rfl⟩)
    | zero => simp only [map_zero]
    | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
    | smul p x _ hx =>
      rw [Algebra.smul_def, map_mul, map_mul (algebraMap A (S j)),
        ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, ← Algebra.smul_def, map_smul, hx]
  let g : S i ≃ₗ[A] S j := { f.toAddEquiv with
    map_smul' := fun a x ↦ by
      change f (a • x) = a • f x
      rw [Algebra.smul_def, hm, ha, Algebra.smul_def] }
  exact ⟨AlgEquiv.ofLinearEquiv g hm⟩

end Algebra.CurveCovers
