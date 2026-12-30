/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Basis.Basic

/-! # Two affine charts over the projective line

Both coordinate rings are viewed inside the same function field. Inverting
the base parameter identifies the rings, and a global section vanishing
over infinity is zero.
-/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k S T F : Type*} [Field k] [CommRing S] [CommRing T] [Field F]
  [Algebra k S] [Algebra k T] [Algebra k F] [Algebra k[X] S] [Algebra k[X] T]
  [IsScalarTower k k[X] S] [IsScalarTower k k[X] T]

/-- The affine charts of a connected proper curve finite over the line.
The parameter of the second chart is the reciprocal of the first one. -/
structure AffinePair (k S T F : Type*) [Field k] [CommRing S] [CommRing T] [Field F]
    [Algebra k S] [Algebra k T] [Algebra k F] [Algebra k[X] S] [Algebra k[X] T] where
  /-- First chart in the common field. -/
  l : S →ₐ[k] F
  /-- Chart about infinity. -/
  r : T →ₐ[k] F
  /-- The first embedding is injective. -/
  il : Function.Injective l
  /-- The second embedding is injective. -/
  ir : Function.Injective r
  /-- Transition on the base. -/
  inv : l (algebraMap k[X] S X) * r (algebraMap k[X] T X) = 1
  /-- Sections of the first chart have finite pole order at infinity. -/
  clear_l (x : S) : ∃ (n : ℕ) (y : T), l x = l (algebraMap k[X] S X) ^ n * r y
  /-- Sections of the second chart have finite pole order at zero. -/
  clear_r (y : T) : ∃ (n : ℕ) (x : S), l x = l (algebraMap k[X] S X) ^ n * r y
  /-- There is no nonzero section of the pullback of `𝒪(-1)`. -/
  neg (x : S) (y : T) : l (algebraMap k[X] S X) * l x = r y → x = 0

namespace AffinePair

variable (P : AffinePair k S T F)

omit [IsScalarTower k k[X] S] [IsScalarTower k k[X] T] in
section

/-- Rational parameter. -/
def t : F := P.l (algebraMap k[X] S X)

/-- Reciprocal parameter. -/
def u : F := P.r (algebraMap k[X] T X)

/-- The parameters are inverse. -/
lemma tu : P.t * P.u = 1 := P.inv

/-- The first parameter is nonzero. -/
lemma t_ne : P.t ≠ 0 := left_ne_zero_of_mul_eq_one P.tu

/-- The second parameter is nonzero. -/
lemma u_ne : P.u ≠ 0 := right_ne_zero_of_mul_eq_one P.tu

/-- Cancel equal powers across the two charts. -/
lemma cancel (n : ℕ) : P.t ^ n * P.u ^ n = 1 := by rw [← mul_pow, P.tu, one_pow]

/-- Sections with a bounded pole along the fibre at infinity. -/
def sections (n : ℕ) : Submodule k S where
  carrier := {x | ∃ y : T, P.l x = P.t ^ n * P.r y}
  add_mem' := by
    rintro x z ⟨y, hy⟩ ⟨w, hw⟩
    exact ⟨y + w, by rw [map_add, hy, hw, map_add, mul_add]⟩
  zero_mem' := ⟨0, by simp only [map_zero, mul_zero]⟩
  smul_mem' := by
    rintro a x ⟨y, hy⟩
    exact ⟨a • y, by rw [map_smul, hy, map_smul, mul_smul_comm]⟩

/-- Increasing the permitted pole order enlarges the space of sections. -/
lemma sections_mono : Monotone P.sections := by
  intro n m h x hx
  obtain ⟨y, hy⟩ := hx
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨algebraMap k[X] T X ^ d * y, ?_⟩
  rw [map_mul, map_pow, pow_add, ← mul_assoc]
  change _ = P.t ^ n * P.t ^ d * P.u ^ d * _
  rw [mul_assoc (P.t ^ n), P.cancel, mul_one, hy]

end

omit [IsScalarTower k k[X] T] in
/-- Evaluation of a first-chart scalar in the common field. -/
lemma left_poly (p : k[X]) : P.l (algebraMap k[X] S p) = aeval P.t p := by
  have h : P.l.comp (IsScalarTower.toAlgHom k k[X] S) = aeval P.t := by
    ext
    rw [aeval_X]
    rfl
  exact AlgHom.congr_fun h p

omit [IsScalarTower k k[X] S] in
/-- Evaluation of a second-chart scalar in the common field. -/
lemma right_poly (p : k[X]) : P.r (algebraMap k[X] T p) = aeval P.u p := by
  have h : P.r.comp (IsScalarTower.toAlgHom k k[X] T) = aeval P.u := by
    ext
    rw [aeval_X]
    rfl
  exact AlgHom.congr_fun h p

omit [IsScalarTower k k[X] S] [IsScalarTower k k[X] T] in
/-- Clearing the pole of a polynomial by reversing its coefficients. -/
lemma reversal (p : k[X]) : aeval P.t p = P.t ^ p.natDegree * aeval P.u p.reverse := by
  let := invertibleOfNonzero P.t_ne
  have hu : P.u = ⅟P.t := by
    apply mul_left_cancel₀ P.t_ne
    rw [P.tu, mul_invOf_self]
  rw [hu, mul_comm, aeval_def, aeval_def, eval₂_reverse_mul_pow]

end AffinePair

end Algebra.CurveCovers
