/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Int.Cast.Lemmas

/-! # Zero-cycles on a scheme -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

/-- Integral zero-cycles, with finite support on the closed points of the scheme. -/
abbrev ZeroCycle (X : Scheme.{u}) := closedPoints X →₀ ℤ

namespace ZeroCycle

variable {X : Scheme.{u}} {A : Type*} [AddCommGroup A]

/-- The cycle with coefficient one at the given closed point. -/
def point (x : closedPoints X) : ZeroCycle X := Finsupp.single x 1

/-- Extend values on closed points by linearity, including negative coefficients. -/
def lift (f : closedPoints X → A) : ZeroCycle X →+ A :=
  Finsupp.liftAddHom fun x ↦ zmultiplesHom A (f x)

@[simp]
theorem lift_point (f : closedPoints X → A) (x : closedPoints X) :
    lift f (point x) = f x := by
  rw [lift, point, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]

/-- Evaluate a homomorphism by summing over the support. -/
theorem lift_apply (f : closedPoints X → A) (z : ZeroCycle X) :
    lift f z = z.sum fun x n ↦ n • f x :=
  Finsupp.liftAddHom_apply _ _

/-- Equality of homomorphisms out of cycles is tested on closed points. -/
theorem hom_ext {f g : ZeroCycle X →+ A} (h : ∀ x, f (point x) = g (point x)) : f = g := by
  apply Finsupp.addHom_ext'
  intro x
  exact AddMonoidHom.ext_int (h x)

end ZeroCycle

end AlgebraicGeometry
