/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.ChartTable

/-! # Closure of the span of a simultaneous polynomial basis -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k I ι : Type*} [Field k] {S : I → Type*} [∀ i, CommRing (S i)]
  [∀ i, Algebra k (S i)] [∀ i, Algebra k[X] (S i)] [∀ i, IsScalarTower k k[X] (S i)]
variable {b : ∀ i, Module.Basis ι k[X] (S i)} {R : Subalgebra k (I → k)}

section General

variable {κ : Type*} {e : ∀ i, Module.Basis κ k (S i)}

omit [∀ i, Algebra k[X] (S i)] [∀ i, IsScalarTower k k[X] (S i)] in
private lemma mul_of_vectors {x y : ∀ i, S i}
    (h : ∀ j, x * vector e j ∈ paramSpan e R) (hy : y ∈ paramSpan e R) :
    x * y ∈ paramSpan e R := by
  induction hy using Submodule.span_induction with
  | mem _ h' =>
    obtain ⟨⟨r, j⟩, rfl⟩ := h'
    rw [mul_left_comm]
    exact scalar_mem _ _ _ (h j)
  | zero => simp only [mul_zero, zero_mem]
  | add _ _ _ _ ha hb => rw [mul_add]; exact (paramSpan e R).add_mem ha hb
  | smul a z _ ha => rw [mul_smul_comm]; exact (paramSpan e R).smul_mem _ ha

end General

/-- Simultaneous monomials are polynomial multiples of columns. -/
lemma vector_polyBasis (b : ∀ i, Module.Basis ι k[X] (S i)) (n : ℕ) (j : ι) :
    vector (polyBasis b) (n, j) = (X ^ n : k[X]) • column b j :=
  funext fun i ↦ polyBasis_apply b i n j

/-- The simultaneous span is stable under powers of the base parameter. -/
lemma pow_mem_chart {x : ∀ i, S i} (hx : x ∈ paramSpan (polyBasis b) R) (n : ℕ) :
    (X ^ n : k[X]) • x ∈ paramSpan (polyBasis b) R := by
  rw [Algebra.smul_def]
  refine mul_of_vectors ?_ hx
  rintro ⟨l, j⟩
  rw [← Algebra.smul_def, vector_polyBasis, ← mul_smul, ← pow_add, ← vector_polyBasis]
  exact vector_mem _ _ _

/-- The span is stable under all polynomial scalars. -/
lemma poly_mem_chart {x : ∀ i, S i} (hx : x ∈ paramSpan (polyBasis b) R) (p : k[X]) :
    p • x ∈ paramSpan (polyBasis b) R := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_smul]; exact (paramSpan _ _).add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_smul, ← Polynomial.algebraMap_eq,
      IsScalarTower.algebraMap_smul]
    exact (paramSpan (polyBasis b) R).smul_mem a (pow_mem_chart hx n)

/-- Closure under multiplication only needs the products of pairs of columns. -/
lemma mul_mem_chart (h : ∀ j l, column b j * column b l ∈ paramSpan (polyBasis b) R)
    {x y : ∀ i, S i} (hx : x ∈ paramSpan (polyBasis b) R)
    (hy : y ∈ paramSpan (polyBasis b) R) : x * y ∈ paramSpan (polyBasis b) R := by
  refine mul_of_vectors ?_ hy
  rintro ⟨m, j⟩
  rw [mul_comm]
  refine mul_of_vectors ?_ hx
  rintro ⟨n, l⟩
  rw [vector_polyBasis, vector_polyBasis, smul_mul_assoc, mul_smul_comm]
  exact pow_mem_chart (pow_mem_chart (h j l) n) m

variable {A : Type*} [CommRing A] [Algebra k A] [Algebra k[X] A]
  [∀ i, Algebra A (S i)] [∀ i, IsScalarTower k A (S i)] [∀ i, IsScalarTower k[X] A (S i)]

omit [Algebra k[X] A] [∀ i, IsScalarTower k[X] A (S i)] in
/-- If the parameter ring contains the coefficient table then every input
admits a simultaneous expansion. -/
lemma BoundedTable.input_mem {s : Set A} (h : BoundedTable b s) (hr : table b s ⊆ R)
    {x : ∀ i, S i} (hx : x ∈ inputs b s) : x ∈ paramSpan (polyBasis b) R :=
  mem_paramSpan _ _ (h x hx) (fun _ h' ↦ hr (Set.mem_iUnion₂.mpr ⟨x, hx, h'⟩))

/-- It suffices to include a spanning set of the fixed base in the table. -/
lemma BoundedTable.base_mem {s : Set A} (h : BoundedTable b s) (hr : table b s ⊆ R)
    (hs : Submodule.span k[X] s = ⊤) (a : A) :
    fromBase (k := k) S a ∈ paramSpan (polyBasis b) R := by
  have ha : a ∈ Submodule.span k[X] s := by rw [hs]; trivial
  induction ha using Submodule.span_induction with
  | mem x hx => exact h.input_mem hr (.inr ⟨x, hx, rfl⟩)
  | zero => simp only [map_zero, zero_mem]
  | add _ _ _ _ hx hy => rw [map_add]; exact (paramSpan _ _).add_mem hx hy
  | smul p a _ hx =>
    have he : fromBase (k := k) S (p • a) = p • fromBase (k := k) S a :=
      funext fun i ↦ by
        change algebraMap A (S i) (p • a) = p • algebraMap A (S i) a
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
    rw [he]
    exact poly_mem_chart hx p

/-- The family algebra over the chosen parameter ring. -/
theorem BoundedTable.exists_frame {s : Set A} (h : BoundedTable b s) (hr : table b s ⊆ R)
    (hs : Submodule.span k[X] s = ⊤) :
    ∃ C : Subalgebra k (∀ i, S i), IsFrame (polyBasis b) R C := by
  have ho : (1 : ∀ i, S i) ∈ paramSpan (polyBasis b) R := by
    simpa using h.base_mem hr hs 1
  refine ⟨{ (paramSpan (polyBasis b) R) with
    mul_mem' := mul_mem_chart (fun j l ↦ h.input_mem hr (.inl ⟨(j, l), rfl⟩))
    algebraMap_mem' := fun a ↦ ?_ }, rfl⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact (paramSpan _ _).smul_mem _ ho

end Algebra.CurveCovers
