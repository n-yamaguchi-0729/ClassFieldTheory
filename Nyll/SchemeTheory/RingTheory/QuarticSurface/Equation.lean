/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod

/-! # A surface over the field with three elements

Its tangent cone has equation `x⁴ + (z² + y²)² = 0`. A branch through
the origin will therefore force a square root of `-1` in its residue
field. The term `y⁵` makes the complement of `y = 0` rational. -/

@[expose] public section

noncomputable section

open Polynomial
open scoped nonZeroDivisors

namespace Algebra.QuarticSurface

/-- The coefficient ring, with first variable `Z` and second variable `Y`. -/
abbrev Plane := Polynomial (Polynomial (ZMod 3))

/-- Defining polynomial, monic in the remaining coordinate. -/
def equation : Polynomial Plane := X ^ 4 + C (((C X : Plane) ^ 2 + X ^ 2) ^ 2 + X ^ 5)

/-- Coordinate ring of the affine surface. -/
abbrev Coord := AdjoinRoot equation

/-- First coordinate, the adjoined root. -/
def x : Coord := AdjoinRoot.root equation

/-- Second coordinate. -/
def y : Coord := AdjoinRoot.of equation X

/-- Third coordinate. -/
def z : Coord := AdjoinRoot.of equation (C X)

/-- Evaluation at any three images of the coordinates. -/
theorem eval_equation {A : Type*} [CommRing A] (ι : Plane →+* A) (u : A) :
    equation.eval₂ ι u = u ^ 4 + ((ι (C X) ^ 2 + ι X ^ 2) ^ 2 + ι X ^ 5) := by
  unfold equation
  rw [eval₂_add, eval₂_X_pow, eval₂_C, map_add, map_pow, map_add, map_pow, map_pow, map_pow]

/-- The identity in the coordinate ring. -/
theorem relation : x ^ 4 + ((z ^ 2 + y ^ 2) ^ 2 + y ^ 5) = 0 := by
  have h := AdjoinRoot.eval₂_root equation
  rw [eval_equation] at h
  exact h

/-- In particular, the coordinate algebra is free over the plane. -/
theorem monic_equation : equation.Monic := monic_X_pow_add_C _ (by decide)

/-- The second coordinate is a non-zero-divisor, before any assertion
that the surface is integral. -/
theorem y_regular : y ∈ Coord⁰ := by
  have : Module.Free Plane Coord := monic_equation.free_adjoinRoot
  apply mem_nonZeroDivisors_iff_right.mpr
  intro a ha
  rw [mul_comm] at ha
  change (algebraMap Plane Coord X) * a = 0 at ha
  rw [← Algebra.smul_def] at ha
  exact ((smul_eq_zero (r := (X : Plane))).mp ha).resolve_left X_ne_zero

/-- Maps out of the coordinate ring are determined by the three coordinates. -/
theorem ext {A : Type*} [CommRing A] {f g : Coord →+* A}
    (hx : f x = g x) (hy : f y = g y) (hz : f z = g z) : f = g := by
  apply AdjoinRoot.ringHom_ext _ hx
  apply Polynomial.ringHom_ext' _ hy
  apply Polynomial.ringHom_ext' _ hz
  exact Subsingleton.elim _ _

/-- The universal point associated to a solution in a commutative algebra. -/
def point {A : Type*} [CommRing A] (ι : ZMod 3 →+* A) (u v w : A)
    (h : u ^ 4 + ((w ^ 2 + v ^ 2) ^ 2 + v ^ 5) = 0) : Coord →+* A :=
  AdjoinRoot.lift (eval₂RingHom (eval₂RingHom ι w) v) u (by
    rw [eval_equation]
    simp only [coe_eval₂RingHom, eval₂_C, eval₂_X]
    exact h)

variable {A : Type*} [CommRing A] (ι : ZMod 3 →+* A) (u v w : A)
    (h : u ^ 4 + ((w ^ 2 + v ^ 2) ^ 2 + v ^ 5) = 0)

theorem point_x : point ι u v w h x = u := AdjoinRoot.lift_root _

theorem point_y : point ι u v w h y = v := by
  unfold point y
  rw [AdjoinRoot.lift_of, coe_eval₂RingHom, eval₂_X]

theorem point_z : point ι u v w h z = w := by
  unfold point z
  rw [AdjoinRoot.lift_of, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, eval₂_X]

end Algebra.QuarticSurface
