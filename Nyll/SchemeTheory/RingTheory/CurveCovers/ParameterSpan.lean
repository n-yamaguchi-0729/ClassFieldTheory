/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Pi

/-! # Simultaneous expansions over a ring of parameter functions -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

variable {k I κ : Type*} [Field k] {S : I → Type*} [∀ i, CommRing (S i)]
  [∀ i, Algebra k (S i)]
variable (e : ∀ i, Module.Basis κ k (S i)) (R : Subalgebra k (I → k))

/-- A scalar parameter as a tuple of sections. -/
def scalarSection (S : I → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra k (S i)] :
    R →ₐ[k] (∀ i, S i) where
  toFun x i := algebraMap k (S i) (x.val i)
  map_add' x y := funext fun i ↦ map_add (algebraMap k (S i)) (x.val i) (y.val i)
  map_mul' x y := funext fun i ↦ map_mul (algebraMap k (S i)) (x.val i) (y.val i)
  map_zero' := funext fun i ↦ map_zero (algebraMap k (S i))
  map_one' := funext fun i ↦ map_one (algebraMap k (S i))
  commutes' _ := rfl

/-- A simultaneous basis vector. -/
def vector (j : κ) : ∀ i, S i := fun i ↦ e i j

/-- Coordinate functions of a tuple of sections. -/
def coeffs (x : ∀ i, S i) : Set (I → k) :=
  Set.range fun j i ↦ (e i).repr (x i) j

/-- The support of the tuple in the common indexing set. -/
def slots (x : ∀ i, S i) : Set κ := {j | ∃ i, (e i).repr (x i) j ≠ 0}

/-- Uniform finite support gives a finite coefficient table. -/
lemma finite_coeffs {x : ∀ i, S i} (hx : (slots e x).Finite) : (coeffs e x).Finite := by
  refine ((hx.image fun j i ↦ (e i).repr (x i) j).insert 0).subset ?_
  rintro _ ⟨j, rfl⟩
  by_cases hj : j ∈ slots e x
  · exact .inr ⟨j, hj, rfl⟩
  · exact .inl (funext fun i ↦ not_ne_iff.mp fun h ↦ hj ⟨i, h⟩)

/-- Span over the parameter ring, expressed as a vector space to keep
the scalar action explicit. -/
def paramSpan : Submodule k (∀ i, S i) :=
  Submodule.span k (Set.range fun p : R × κ ↦ scalarSection R S p.1 * vector e p.2)

/-- Every parameter multiple of a basis vector is in the span. -/
lemma mul_vector_mem (r : R) (j : κ) :
    scalarSection R S r * vector e j ∈ paramSpan e R :=
  Submodule.subset_span ⟨(r, j), rfl⟩

/-- Each basis vector is in the simultaneous span. -/
lemma vector_mem (j : κ) : vector e j ∈ paramSpan e R := by
  simpa using mul_vector_mem e R 1 j

/-- The span is stable under multiplication by a parameter. -/
lemma scalar_mem (r : R) {x : ∀ i, S i} (hx : x ∈ paramSpan e R) :
    scalarSection R S r * x ∈ paramSpan e R := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨s, j⟩, rfl⟩ := h
    simpa only [map_mul, mul_assoc] using mul_vector_mem e R (r * s) j
  | zero => simp only [mul_zero, zero_mem]
  | add _ _ _ _ ha hb => rw [mul_add]; exact (paramSpan e R).add_mem ha hb
  | smul a x _ h => rw [mul_smul_comm]; exact (paramSpan e R).smul_mem _ h

/-- Sufficient criterion for a simultaneous expansion. -/
lemma mem_paramSpan {x : ∀ i, S i} (hx : (slots e x).Finite) (hr : coeffs e x ⊆ R) :
    x ∈ paramSpan e R := by
  classical
  let r (j : κ) : R := ⟨fun i ↦ (e i).repr (x i) j, hr ⟨j, rfl⟩⟩
  have h : (∑ j ∈ hx.toFinset, scalarSection R S (r j) * vector e j) = x := by
    funext i
    rw [Finset.sum_apply]
    change (∑ j ∈ hx.toFinset, algebraMap k (S i) ((e i).repr (x i) j) * e i j) = _
    simp_rw [← Algebra.smul_def]
    have he := (e i).linearCombination_repr (x i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at he
    refine Eq.trans (Finset.sum_subset ?_ ?_).symm he
    · intro j hj
      exact hx.mem_toFinset.mpr ⟨i, Finsupp.mem_support_iff.mp hj⟩
    · intro j _ hj
      simp only [Finsupp.notMem_support_iff.mp hj, zero_smul]
  rw [← h]
  exact Submodule.sum_mem _ fun j _ ↦ mul_vector_mem e R _ _

end Algebra.CurveCovers
