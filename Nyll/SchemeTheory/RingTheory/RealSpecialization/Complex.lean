/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.RealSpecialization.FiniteType
public import Mathlib.Basic.Complex.Basic

/-! # Specialization preserving reality and one failure of reality -/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace RealSpecialization

variable {R : Type*} [CommRing R] (φ : R →+* ℂ)

private theorem coordinates [Algebra.FiniteType ℤ R] (t : ℝ) :
    ∃ A : Subalgebra ℤ ℝ, Algebra.FiniteType ℤ A ∧ t ∈ A ∧
      ∀ x, (φ x).re ∈ A ∧ (φ x).im ∈ A := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := R)
  let u := insert t (s.image (fun r => (φ r).re) ∪ s.image (fun r => (φ r).im))
  let A := Algebra.adjoin ℤ (u : Set ℝ)
  have h (x) (hx : x ∈ u) : x ∈ A := Algebra.subset_adjoin hx
  refine ⟨A, A.fg_iff_finiteType.mp (Subalgebra.fg_adjoin_finset _),
    h t (Finset.mem_insert_self _ _), fun x => ?_⟩
  have hx : x ∈ Algebra.adjoin ℤ (s : Set R) := by rw [hs]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    exact ⟨h _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hx))), h _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hx)))⟩
  | algebraMap n =>
    simp only [algebraMap_int_eq, Int.coe_castRingHom, map_intCast, Complex.intCast_re,
      Complex.intCast_im]
    exact ⟨A.intCast_mem n, A.zero_mem⟩
  | add a b _ _ ha hb =>
    rw [map_add, Complex.add_re, Complex.add_im]
    exact ⟨A.add_mem ha.1 hb.1, A.add_mem ha.2 hb.2⟩
  | mul a b _ _ ha hb =>
    rw [map_mul, Complex.mul_re, Complex.mul_im]
    exact ⟨A.sub_mem (A.mul_mem ha.1 hb.1) (A.mul_mem ha.2 hb.2),
      A.add_mem (A.mul_mem ha.1 hb.2) (A.mul_mem ha.2 hb.1)⟩

variable (A : Subalgebra ℤ ℝ) (ha : ∀ x, (φ x).re ∈ A ∧ (φ x).im ∈ A) (g : A →+* ℝ)

/-- Apply a real specialization to both coordinates. -/
def specialize : R →+* ℂ :=
  let a (x : R) : A := ⟨(φ x).re, (ha x).1⟩
  let b (x : R) : A := ⟨(φ x).im, (ha x).2⟩
  { toFun x := ⟨g (a x), g (b x)⟩
    map_zero' := by
      rw [show a 0 = 0 from Subtype.ext (by
          simp only [map_zero, Complex.zero_re, ZeroMemClass.coe_zero, a]),
        show b 0 = 0 from Subtype.ext (by
            simp only [map_zero, Complex.zero_im, ZeroMemClass.coe_zero, b]), map_zero]
      rfl
    map_one' := by
      rw [show a 1 = 1 from Subtype.ext (by
          simp only [map_one, Complex.one_re, OneMemClass.coe_one, a]),
        show b 1 = 0 from Subtype.ext (by
            simp only [map_one, Complex.one_im, ZeroMemClass.coe_zero, b]), map_zero, map_one]
      rfl
    map_add' x y := by
      rw [show a (x + y) = a x + a y from Subtype.ext (by
          simp only [map_add, Complex.add_re, AddMemClass.mk_add_mk, a]),
        show b (x + y) = b x + b y from Subtype.ext (by
            simp only [map_add, Complex.add_im, AddMemClass.mk_add_mk, b]), map_add, map_add]
      rfl
    map_mul' x y := by
      rw [show a (x * y) = a x * a y - b x * b y from Subtype.ext (by
          simp only [map_mul, Complex.mul_re, MulMemClass.mk_mul_mk, AddSubgroupClass.coe_sub, a,
            b]),
        show b (x * y) = a x * b y + b x * a y from Subtype.ext (by
            simp only [map_mul, Complex.mul_im, MulMemClass.mk_mul_mk, AddMemClass.mk_add_mk, a,
              b])]
      simp only [map_sub, map_add, map_mul]
      exact (Complex.mk_mul_mk _ _ _ _).symm }

/-- A nonreal value can be kept nonreal while all real values become
real algebraic. Inverting its imaginary part is the only inequation required. -/
theorem exists_nonreal_specialization [Algebra.FiniteType ℤ R]
    (z : R) (hz : conj (φ z) ≠ φ z) :
    ∃ ψ : R →+* ℂ, conj (ψ z) ≠ ψ z ∧
      ∀ x : R, conj (φ x) = φ x → ∃ r : AlgebraicReal, ψ x = (r : ℝ) := by
  obtain ⟨D, _, ht, hd⟩ := coordinates φ (φ z).im⁻¹
  obtain ⟨f⟩ := exists_algebraic_real D.val.toRingHom
  let k := (algebraMap AlgebraicReal ℝ).comp f
  refine ⟨specialize φ D hd k, ?_, fun x hx => ⟨f ⟨(φ x).re, (hd x).1⟩, ?_⟩⟩
  · let a : D := ⟨(φ z).im, (hd z).2⟩
    have hu : IsUnit a := IsUnit.of_mul_eq_one ⟨(φ z).im⁻¹, ht⟩
      (Subtype.ext (mul_inv_cancel₀ (mt Complex.conj_eq_iff_im.mpr hz)))
    exact mt Complex.conj_eq_iff_im.mp (hu.map k).ne_zero
  · have h₀ : (⟨(φ x).im, (hd x).2⟩ : D) = 0 := Subtype.ext (Complex.conj_eq_iff_im.mp hx)
    exact Complex.ext rfl ((congrArg k h₀).trans (map_zero k))

end RealSpecialization
