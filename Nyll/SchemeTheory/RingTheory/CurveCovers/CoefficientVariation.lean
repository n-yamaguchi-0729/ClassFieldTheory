/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.FamilyTangents
public import Nyll.SchemeTheory.RingTheory.CurveCovers.ChartSpan

/-! # First variations of the coefficients of a multiplication table -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

variable {k I κ : Type*} [Field k] {S : I → Type*} [∀ i, CommRing (S i)]
  [∀ i, Algebra k (S i)]
variable {e : ∀ i, Module.Basis κ k (S i)} {R : Subalgebra k (I → k)}
  {C : Subalgebra k (∀ i, S i)} {H : IsFrame e R C}
variable {A : Type*} [CommRing A] [Algebra k A] [∀ i, Algebra A (S i)]
  [∀ i, IsScalarTower k A (S i)]

variable {h : HasBase A C} {i : I} {d : R →ₗ[k] k}

/-- If the basis is stationary, the variation of a coordinate is the
corresponding coordinate of the variation. -/
theorem RelativeTangent.coord (D : RelativeTangent H h i d)
    (hb : ∀ j, D.D (H.vec j) = 0) (l : κ) (x : C) :
    ∃ r : R, (∀ a, r.val a = (e a).repr (x.val a) l) ∧ d r = (e i).repr (D.D x) l := by
  classical
  induction x using H.induction with
  | hz => exact ⟨0, fun a ↦ by simp, by simp only [map_zero, zero_apply]⟩
  | hm r j =>
    have he (a : I) : (H.params r * H.vec j).val a = r.val a • e a j := by
      rw [Algebra.smul_def]
      rfl
    have hv : D.D (H.params r * H.vec j) = d r • e i j := by
      rw [D.leibniz, hb, mul_zero, zero_add, D.param, mul_comm, ← Algebra.smul_def]
      rfl
    by_cases hj : j = l
    · exact ⟨r, fun a ↦ by rw [he]; simp only [hj, map_smul, Module.Basis.repr_self,
        Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same], by
        rw [hv]
        simp only [hj, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
          Finsupp.single_eq_same]⟩
    · exact ⟨0, fun a ↦ by rw [he]; simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_smul,
        Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, ne_eq, hj,
        not_false_eq_true, Finsupp.single_eq_of_ne'], by
        rw [hv]
        simp only [map_zero, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
          mul_one, ne_eq, hj, not_false_eq_true, Finsupp.single_eq_of_ne']⟩
  | ha x y hx hy =>
    obtain ⟨r, hr, hr'⟩ := hx
    obtain ⟨s, hs, hs'⟩ := hy
    exact ⟨r + s, fun a ↦ by
        simp only [AddMemClass.coe_add, Pi.add_apply, hr, hs, map_add,
          add_apply], by simp only [map_add, hr', hs', add_apply]⟩
  | hs a x hx =>
    obtain ⟨r, hr, hr'⟩ := hx
    exact ⟨a • r, fun j ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, hr, smul_eq_mul, map_smul,
          smul_apply], by simp only [map_smul, hr', smul_eq_mul, smul_apply]⟩

/-- A stationary section has stationary coefficients when the frame is fixed. -/
lemma RelativeTangent.coeffs_zero (D : RelativeTangent H h i d)
    (hb : ∀ j, D.D (H.vec j) = 0) (x : C) (hx : D.D x = 0) (r : R)
    (hr : r.val ∈ coeffs e x.val) : d r = 0 := by
  obtain ⟨l, hl⟩ := hr
  obtain ⟨s, hs, hs'⟩ := D.coord hb l x
  rw [show r = s from Subtype.ext (hl.symm.trans (funext hs).symm), hs', hx, map_zero]
  rfl

section Polynomial

open Polynomial

variable {ι : Type*} [∀ a, Algebra k[X] (S a)] [∀ a, IsScalarTower k k[X] (S a)]
  {b : ∀ a, Module.Basis ι k[X] (S a)}
  {G : IsFrame (polyBasis b) R C}

/-- Rigidity of the table follows from rigidity of the monomial basis. -/
theorem RelativeTangent.table_zero (D : RelativeTangent G h i d)
    (hb : ∀ j, D.D (G.vec j) = 0) {s : Set A} (r : R) (hr : r.val ∈ table b s) :
    d r = 0 := by
  obtain ⟨x, hx, hr'⟩ := Set.mem_iUnion₂.mp hr
  rcases hx with ⟨⟨j, l⟩, rfl⟩ | ⟨a, _, rfl⟩
  · have he (j : ι) : (G.vec (0, j)).val = column b j := by
      change vector (polyBasis b) _ = _
      rw [vector_polyBasis, pow_zero, one_smul]
    apply D.coeffs_zero hb (G.vec (0, j) * G.vec (0, l)) _ r
    · simpa only [Subalgebra.coe_mul, he] using hr'
    · rw [D.leibniz, hb, hb, mul_zero, mul_zero, add_zero]
  · exact D.coeffs_zero hb (h.inc a) (D.base a) r hr'

end Polynomial

end Algebra.CurveCovers
