/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.SplitBasis
public import Nyll.SchemeTheory.RingTheory.CurveCovers.DiagonalBasis

/-! # Comparing cleared diagonals without tensor products of fraction fields -/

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

variable (B : P.SplitBasis ι)

/-- Compare individual coordinates of two expressions for the same section. -/
lemma coord [Finite ι] {n : ℕ} {x : S} {y : T} (hxy : P.l x = P.t ^ n * P.r y) (i : ι) :
    aeval P.t (B.b.repr x i) * P.t ^ B.w i = P.t ^ n * aeval P.u (B.e.repr y i) := by
  rw [← B.transition_repr hxy, P.transition_eval _ _ _ (B.toReduced.weighted_degree ⟨y, hxy⟩ i)]

private lemma entry [Finite ι] (i j l : ι) :
    aeval P.t (B.b.repr (B.b l * B.b j) i) * P.t ^ B.w i * P.u ^ B.w l =
      P.t ^ B.w j * aeval P.u (B.e.repr (B.e j * B.e l) i) := by
  have h : P.l (B.b l * B.b j) = P.t ^ (B.w j + B.w l) * P.r (B.e j * B.e l) := by
    rw [map_mul, map_mul, B.rel, B.rel, pow_add]
    ring
  rw [B.coord h, pow_add, mul_right_comm, mul_assoc (P.t ^ B.w j), P.cancel, mul_one]

/-- The dual coordinates transform by the opposite weights, up to the
two denominators. The two expressions are the same double sum. -/
lemma compare_dual [Fintype ι] {c : ι → S} {z : ι → T} {d f : k[X]}
    (hc : (∑ j, c j * B.b j) = algebraMap k[X] S d)
    (hc' : ∀ s i, s * c i = ∑ j, B.b.repr (s * B.b j) i • c j)
    (hz : (∑ j, z j * B.e j) = algebraMap k[X] T f)
    (hz' : ∀ s i, s * z i = ∑ j, B.e.repr (s * B.e j) i • z j)
    (i : ι) :
    P.t ^ B.w i * P.r (algebraMap k[X] T f) * P.l (c i) =
      P.l (algebraMap k[X] S d) * P.r (z i) := by
  have hr (l : ι) : P.r (B.e l) = P.u ^ B.w l * P.l (B.b l) := by
    rw [B.rel, ← mul_assoc, mul_comm (P.u ^ B.w l), P.cancel, one_mul]
  rw [← hz, ← hc, map_sum, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  simp only [map_mul]
  conv_lhs =>
    arg 2
    ext l
    rw [hr, ← mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← map_mul, hc', map_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  conv_rhs =>
    arg 2
    ext j
    rw [B.rel, mul_assoc, mul_assoc, ← map_mul, hz', map_sum, Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul P.l, map_mul P.r, P.left_poly, P.right_poly]
  linear_combination P.l (c j) * P.r (z l) * B.entry i j l

end SplitBasis

end AffinePair

end Algebra.CurveCovers
