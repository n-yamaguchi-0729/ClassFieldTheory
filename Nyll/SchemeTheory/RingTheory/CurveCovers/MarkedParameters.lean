/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.MarkedVariation
public import Nyll.SchemeTheory.RingTheory.CurveCovers.CoefficientVariation

/-! # Marked columns of a polynomial family -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k I ι : Type*} [Field k] {S : I → Type*} [∀ i, CommRing (S i)]
  [∀ i, Algebra k (S i)] [∀ i, Algebra k[X] (S i)] [∀ i, IsScalarTower k k[X] (S i)]
variable {b : ∀ i, Module.Basis ι k[X] (S i)} {R : Subalgebra k (I → k)}
variable {A : Type*} [CommRing A] [Algebra k A] [Algebra k[X] A]
  [∀ i, Algebra A (S i)] [∀ i, IsScalarTower k A (S i)] [∀ i, IsScalarTower k[X] A (S i)]
variable {C : Subalgebra k (∀ i, S i)} {H : IsFrame (polyBasis b) R C}
  {h : HasBase A C} {i : I} {d : R →ₗ[k] k} {J : Type*}
  {m : J → ∀ i, S i →ₐ[k] k}

/-- Parameters recording the values of the polynomial basis at the markings. -/
def markTable (b : ∀ i, Module.Basis ι k[X] (S i)) (m : J → ∀ i, S i →ₐ[k] k) :
    Set (I → k) := Set.range fun p : J × ι ↦ fun a ↦ m p.1 a (b a p.2)

omit [Algebra k[X] A] [∀ i, IsScalarTower k[X] A (S i)] in
/-- Values of a column as a simultaneous function. -/
lemma IsFrame.column_values (H : IsFrame (polyBasis b) R C) (j : ι) (m : ∀ i, S i →ₐ[k] k) :
    values m C (H.vec (0, j)) = fun a ↦ m a (b a j) := by
  funext a
  change m a (polyBasis b a (0, j)) = _
  rw [polyBasis_apply, pow_zero, one_smul]

/-- A monomial section is the product of a fixed base function and a column. -/
lemma IsFrame.monomial (H : IsFrame (polyBasis b) R C) (h : HasBase A C) (n : ℕ) (j : ι) :
    H.vec (n, j) = h.inc (algebraMap k[X] A (X ^ n)) * H.vec (0, j) := by
  apply Subtype.ext
  change vector (polyBasis b) (n, j) = fromBase (k := k) S (algebraMap k[X] A (X ^ n)) *
    vector (polyBasis b) (0, j)
  rw [vector_polyBasis, vector_polyBasis, pow_zero, one_smul, Algebra.smul_def]
  congr 1
  exact funext fun i ↦ IsScalarTower.algebraMap_apply k[X] A (S i) _

/-- A stationary polynomial basis gives a stationary monomial basis. -/
theorem RelativeTangent.monomial_zero (D : RelativeTangent H h i d)
    (hz : ∀ j, D.D (H.vec (0, j)) = 0) (q : ℕ × ι) : D.D (H.vec q) = 0 := by
  obtain ⟨n, j⟩ := q
  rw [H.monomial h, D.leibniz, hz, D.base, mul_zero, mul_zero, add_zero]

/-- All sections evaluate in the parameter ring if the columns do. -/
theorem IsFrame.column_params (H : IsFrame (polyBasis b) R C)
    (h : HasBase A C) (hm : ∀ j, FixedMark A (m j)) (hr : markTable b m ⊆ R)
    (j : J) (x : C) : values (m j) C x ∈ R := by
  apply H.values_mem _ x
  rintro ⟨n, l⟩
  obtain ⟨c, hc⟩ := hm j (algebraMap k[X] A (X ^ n))
  have he : values (m j) C (h.inc (algebraMap k[X] A (X ^ n))) = algebraMap k (I → k) c :=
    funext hc
  change values (m j) C (H.vec (n, l)) ∈ R
  rw [H.monomial h, map_mul, he, H.column_values]
  exact R.mul_mem (R.algebraMap_mem _) (hr ⟨(j, l), rfl⟩)

/-- The variation of a marked parameter is the evaluation of the tangent column. -/
theorem RelativeTangent.column_mark [FormallyUnramified A (S i)]
    (D : RelativeTangent H h i d) (hd : PointLeibniz (point R i) d)
    (hm : ∀ j, FixedMark A (m j)) (hr : markTable b m ⊆ R)
    (j : J) (l : ι) (r : R) (he : r.val = fun a ↦ m j a (b a l)) :
    m j i (D.D (H.vec (0, l))) = d r :=
  D.at_mark hd (hm j) (H.column_params h hm hr j) _ _ (he.trans (H.column_values _ _).symm)

end Algebra.CurveCovers
