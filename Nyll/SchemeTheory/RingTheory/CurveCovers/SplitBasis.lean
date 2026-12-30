/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.WeightedDegree

/-! # Splitting a finite direct image on the projective line

A reduced basis on the affine chart, divided by the respective powers of
the parameter, spans the chart at infinity.
-/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k S T F : Type*} [Field k] [CommRing S] [CommRing T] [Field F]
  [Algebra k S] [Algebra k T] [Algebra k F] [Algebra k[X] S] [Algebra k[X] T]
  [IsScalarTower k k[X] S] [IsScalarTower k k[X] T]

namespace AffinePair

variable {P : AffinePair k S T F} {ι : Type*}

/-- A pole-adapted basis together with the associated basis at infinity. -/
structure SplitBasis (P : AffinePair k S T F) (ι : Type*) extends P.Reduced ι where
  /-- A basis over the reciprocal polynomial ring. -/
  e : Module.Basis ι k[X] T
  /-- Diagonal transition on the overlap. -/
  rel (i : ι) : P.l (b i) = P.t ^ w i * P.r (e i)

/-- Polynomial on the other chart obtained after dividing a section of weight
`w` by the `n`-th power of the parameter. -/
def transition (w n : ℕ) (p : k[X]) : k[X] :=
  X ^ (n - (p.natDegree + w)) * p.reverse

omit [IsScalarTower k k[X] S] [IsScalarTower k k[X] T] in
/-- Scalar transition formula. -/
lemma transition_eval (P : AffinePair k S T F) (w n : ℕ) (p : k[X])
    (h : p ≠ 0 → p.natDegree + w ≤ n) :
    aeval P.t p * P.t ^ w = P.t ^ n * aeval P.u (transition w n p) := by
  by_cases hp : p = 0
  · simp only [hp, map_zero, zero_mul, transition, natDegree_zero, zero_add, reverse_zero,
      mul_zero]
  rw [P.reversal, mul_right_comm, ← pow_add, transition, map_mul, map_pow, aeval_X,
    ← mul_assoc]
  congr 1
  nth_rw 1 [← Nat.add_sub_of_le (h hp)]
  conv_rhs => rw [pow_add, mul_assoc, P.cancel, mul_one]

/-- Convert an expansion in a reduced basis to the reciprocal chart. -/
lemma Reduced.transition_sum [Fintype ι] (B : P.Reduced ι) (e : ι → T)
    (he : ∀ i, P.l (B.b i) = P.t ^ B.w i * P.r (e i)) {n : ℕ} {x : S} {y : T}
    (hxy : P.l x = P.t ^ n * P.r y) :
    (∑ i, transition (B.w i) n (B.b.repr x i) • e i) = y := by
  apply P.ir
  apply mul_left_cancel₀ (pow_ne_zero n P.t_ne)
  rw [← hxy, map_sum, Finset.mul_sum]
  conv_rhs => rw [← B.b.sum_repr x, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, P.left_poly, P.right_poly, he,
    ← mul_assoc, ← mul_assoc, P.transition_eval _ _ _ (B.weighted_degree ⟨y, hxy⟩ i)]

/-- A reduced basis extends over the opposite chart when the ranks agree. -/
theorem Reduced.split [Finite ι] (B : P.Reduced ι)
    (hr : Module.finrank k[X] S = Module.finrank k[X] T) :
    ∃ E : P.SplitBasis ι, E.toReduced = B := by
  classical
  let := Fintype.ofFinite ι
  choose e he using fun i ↦ show ∃ z, P.l (B.b i) = P.t ^ B.w i * P.r z from B.bound i
  have hs : ⊤ ≤ Submodule.span k[X] (Set.range e) := by
    intro y _
    obtain ⟨n, x, h⟩ := P.clear_r y
    rw [← B.transition_sum e he (n := n) (x := x) h]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hc := (Module.finrank_eq_card_basis B.b).symm.trans hr
  let e' := basisOfTopLeSpanOfCardEqFinrank e hs hc
  refine ⟨⟨B, e', fun i ↦ ?_⟩, rfl⟩
  rw [show ⇑e' = e from coe_basisOfTopLeSpanOfCardEqFinrank _ _ _]
  exact he i

/-- Exact coordinate change of an individual polynomial in a split basis. -/
lemma SplitBasis.transition_repr [Finite ι] (B : P.SplitBasis ι)
    {x : S} {y : T} {n : ℕ} (h : P.l x = P.t ^ n * P.r y) (j : ι) :
    transition (B.w j) n (B.b.repr x j) = B.e.repr y j := by
  classical
  let := Fintype.ofFinite ι
  simpa [map_sum, map_smul, Module.Basis.repr_self, smul_apply, Finsupp.single_apply]
    using congrArg (B.e.coord j) (B.toReduced.transition_sum B.e B.rel h)

end AffinePair

end Algebra.CurveCovers
