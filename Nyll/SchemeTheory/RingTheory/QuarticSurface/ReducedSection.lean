/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.QuarticSurface.Equation
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! # The divisor cut out by the second coordinate is reduced -/

@[expose] public section

noncomputable section

open Polynomial
open scoped nonZeroDivisors

namespace Algebra.QuarticSurface

/-- Equation of the plane section at `y = 0`. -/
def slice : Plane := X ^ 4 + C (X ^ 4)

private theorem slice_squarefree : Squarefree slice := by
  have h4 : (↑(4 : ℕ) : Polynomial (ZMod 3)) = 1 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Nat.cast_add, CharP.cast_eq_zero _ 3, zero_add,
      Nat.cast_one]
  have hd : derivative slice = X ^ 3 := by
    rw [slice, derivative_add, derivative_X_pow, derivative_C, h4, map_one, one_mul, add_zero]
  have hx : IsRelPrime X slice := by
    rw [irreducible_X.isRelPrime_iff_not_dvd, X_dvd_iff, slice, coeff_add, coeff_C_zero,
      coeff_X_pow, ite_eq_right (by decide), zero_add]
    exact pow_ne_zero _ X_ne_zero
  intro a ha
  have hk := pow_sub_one_dvd_derivative_of_pow_dvd (p := slice) (q := a) (n := 2)
    (by rw [pow_two]; exact ha)
  rw [hd, show 2 - 1 = 1 from rfl, pow_one] at hk
  exact (hx.pow_left (m := 3)) hk (dvd_of_mul_right_dvd ha)

/-- Reduction of all three coordinates on the slice. -/
def specialize : Coord →+* AdjoinRoot slice :=
  point ((AdjoinRoot.of slice).comp C) (AdjoinRoot.root slice) 0 (AdjoinRoot.of slice X)
    (by
      have he {A : Type} [CommRing A] (ι : Polynomial (ZMod 3) →+* A) (a : A) :
          slice.eval₂ ι a = a ^ 4 + ι X ^ 4 := by
        rw [slice, eval₂_add, eval₂_X_pow, eval₂_C, map_pow]
      rw [zero_pow (by decide), add_zero, ← pow_mul, zero_pow (by decide), add_zero]
      exact (he _ _).symm.trans (AdjoinRoot.eval₂_root slice))

/-- The image of `y` is zero in the reduced test ring. -/
theorem specialize_y : specialize y = 0 := point_y _ _ _ _ _

private theorem specialize_dvd {a : Coord} (ha : specialize a = 0) : y ∣ a := by
  let I := Ideal.span {y}
  let u := Ideal.Quotient.mk I
  have hu : u y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by rfl))
  let b := eval₂RingHom (u.comp ((AdjoinRoot.of equation).comp (C.comp C))) (u z)
  have h : slice.eval₂ b (u x) = 0 := by
    have h0 := congrArg u relation
    rw [map_add, map_pow, map_add, map_pow, map_add, map_pow, map_pow, map_pow, hu,
      zero_pow (by decide), add_zero, zero_pow (by decide), add_zero, ← pow_mul, map_zero] at h0
    rw [slice, eval₂_add, eval₂_X_pow, eval₂_C, map_pow, coe_eval₂RingHom, eval₂_X]
    exact h0
  let s := AdjoinRoot.lift b (u x) h
  have he : s.comp specialize = u := by
    apply ext
    · rw [RingHom.comp_apply, specialize, point_x]
      exact AdjoinRoot.lift_root h
    · rw [RingHom.comp_apply, specialize_y, map_zero, hu]
    · rw [RingHom.comp_apply, specialize, point_z]
      unfold s
      rw [AdjoinRoot.lift_of]
      exact eval₂_X _ _
  have hu' : u a = 0 := by rw [← he, RingHom.comp_apply, ha, map_zero]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hu')

/-- Reducedness of the principal divisor. -/
theorem y_radical : IsRadical y := by
  have : IsReduced (AdjoinRoot slice) :=
    AdjoinRoot.isReduced_iff_isRadical.mpr slice_squarefree.isRadical
  rintro n a ⟨b, hb⟩
  apply specialize_dvd
  apply IsReduced.eq_zero
  exact ⟨n, by rw [← map_pow, hb, map_mul, specialize_y, zero_mul]⟩

end Algebra.QuarticSurface
