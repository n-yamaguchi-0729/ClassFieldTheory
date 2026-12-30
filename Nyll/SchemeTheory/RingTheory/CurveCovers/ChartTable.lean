/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.SimultaneousBasis
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # Finite tables for families with bounded polynomial degrees -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k I ι : Type*} [Field k] {S : I → Type*} [∀ i, CommRing (S i)]
  [∀ i, Algebra k (S i)] [∀ i, Algebra k[X] (S i)] [∀ i, IsScalarTower k k[X] (S i)]
variable (b : ∀ i, Module.Basis ι k[X] (S i))

/-- The basis consisting of all monomial multiples on each chart. -/
def polyBasis (i : I) : Module.Basis (ℕ × ι) k (S i) :=
  (basisMonomials k).smulTower (b i)

/-- Polynomial coordinates in a monomial basis. -/
lemma polyBasis_repr (i : I) (x : S i) (n : ℕ) (j : ι) :
    (polyBasis b i).repr x (n, j) = ((b i).repr x j).coeff n := by
  rw [polyBasis, Module.Basis.smulTower_repr_mk]
  rfl

/-- Evaluation of a basis monomial. -/
lemma polyBasis_apply (i : I) (n : ℕ) (j : ι) : polyBasis b i (n, j) = (X ^ n : k[X]) • b i j := by
  simp only [polyBasis, Module.Basis.smulTower_apply, coe_basisMonomials,
      ← C_mul_X_pow_eq_monomial, map_one, one_mul]

/-- A tuple with uniformly bounded polynomial degrees has finite support. -/
lemma finite_slots_of_degree [Finite ι] (x : ∀ i, S i) (N : ℕ)
    (hx : ∀ i j, ((b i).repr (x i) j).natDegree ≤ N) :
    (slots (polyBasis b) x).Finite := by
  refine ((Set.finite_Iic N).prod (Set.finite_univ (α := ι))).subset ?_
  rintro ⟨n, j⟩ ⟨i, hi⟩
  rw [polyBasis_repr] at hi
  exact ⟨(le_natDegree_of_ne_zero hi).trans (hx i j), Set.mem_univ _⟩

/-- Tuple of polynomial basis elements. -/
def column (j : ι) : ∀ i, S i := fun i ↦ b i j

variable {A : Type*} [CommRing A] [Algebra k A] [∀ i, Algebra A (S i)]
  [∀ i, IsScalarTower k A (S i)]

/-- Simultaneous image of a section of the fixed base. -/
def fromBase (S : I → Type*) [∀ i, CommRing (S i)] [∀ i, Algebra k (S i)]
    [∀ i, Algebra A (S i)] [∀ i, IsScalarTower k A (S i)] : A →ₐ[k] (∀ i, S i) :=
  AlgHom.pi fun i ↦ IsScalarTower.toAlgHom k A (S i)

/-- Products and images whose coefficients specify the algebra over the base. -/
def inputs (s : Set A) : Set (∀ i, S i) :=
  Set.range (fun q : ι × ι ↦ column b q.1 * column b q.2) ∪ fromBase (k := k) S '' s

/-- The support of each input is finite across the family. -/
def BoundedTable (s : Set A) : Prop :=
  ∀ x ∈ inputs b s, (slots (polyBasis b) x).Finite

/-- Functions on the index set specifying all the multiplication tables and
images of the chosen sections of the base. -/
def table (s : Set A) : Set (I → k) :=
  ⋃ x ∈ inputs b s, coeffs (polyBasis b) x

/-- Bounded families have finite coefficient tables. -/
lemma finite_table [Finite ι] {s : Set A} (hs : s.Finite) (h : BoundedTable b s) :
    (table b s).Finite := by
  have hi : (inputs b s).Finite := (Set.finite_range _).union (hs.image _)
  exact hi.biUnion fun x hx ↦ finite_coeffs _ (h x hx)

end Algebra.CurveCovers
