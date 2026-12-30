/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.SplitBasis

/-! # Degree bounds in both polynomial frames -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k S T F : Type*} [Field k] [CommRing S] [CommRing T] [Field F]
  [Algebra k S] [Algebra k T] [Algebra k F] [Algebra k[X] S] [Algebra k[X] T]
  [IsScalarTower k k[X] S] [IsScalarTower k k[X] T]

namespace AffinePair

variable {P : AffinePair k S T F} {ι : Type*}

namespace SplitBasis

variable [Finite ι] (B : P.SplitBasis ι)

/-- Every first-chart coordinate has degree at most the pole bound. -/
lemma degree_left {x : S} {n : ℕ} (hx : x ∈ P.sections n) (j : ι) :
    (B.b.repr x j).natDegree ≤ n := by
  by_cases hj : B.b.repr x j = 0
  · simp only [hj, natDegree_zero, zero_le]
  · exact le_trans (Nat.le_add_right _ _) (B.toReduced.weighted_degree hx j hj)

/-- Every second-chart coordinate has degree at most the pole bound at zero. -/
lemma degree_right {x : S} {y : T} {n : ℕ} (h : P.l x = P.t ^ n * P.r y) (j : ι) :
    (B.e.repr y j).natDegree ≤ n := by
  rw [← B.transition_repr h, transition]
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  have h₁ := (B.b.repr x j).reverse_natDegree_le
  have h₂ := B.degree_left (n := n) (x := x) ⟨y, h⟩ j
  omega

end SplitBasis

end AffinePair

end Algebra.CurveCovers
