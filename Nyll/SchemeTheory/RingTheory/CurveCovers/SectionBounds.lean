/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.MinimalWeights

/-! # Multiplication and pole bounds -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k S T F : Type*} [Field k] [CommRing S] [CommRing T] [Field F]
  [Algebra k S] [Algebra k T] [Algebra k F] [Algebra k[X] S] [Algebra k[X] T]
  [IsScalarTower k k[X] S] [IsScalarTower k k[X] T]

namespace AffinePair

variable {P : AffinePair k S T F} {ι : Type*}

omit [IsScalarTower k k[X] S] [IsScalarTower k k[X] T] in
/-- Multiply sections with prescribed pole bounds. -/
lemma sections_mul {x y : S} {m n : ℕ} (hx : x ∈ P.sections m) (hy : y ∈ P.sections n) :
    x * y ∈ P.sections (m + n) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a * b, by rw [map_mul, ha, hb, map_mul, pow_add, mul_mul_mul_comm]⟩

/-- Polynomial multiples of a section have the expected pole bound. -/
lemma sections_smul {x : S} {n : ℕ} (hx : x ∈ P.sections n) (p : k[X]) :
    p • x ∈ P.sections (p.natDegree + n) := by
  have hp : algebraMap k[X] S p ∈ P.sections p.natDegree := by
    exact ⟨algebraMap k[X] T p.reverse, by rw [P.left_poly, P.right_poly, P.reversal]⟩
  rw [Algebra.smul_def]
  exact sections_mul hp hx

omit [IsScalarTower k k[X] S] [IsScalarTower k k[X] T] in
/-- Dividing away the common power in a leading relation produces a
forbidden pivot. -/
lemma Reduced.no_pivot (B : P.Reduced ι) {i : ι} {m : ℕ} (hm : 0 < m) (hi : B.w i ≤ m)
    {x : S} (hx : (X ^ (m - B.w i) : k[X]) • x ∈ P.sections (m - 1)) :
    ¬ IsUnit (B.b.repr x i) := by
  obtain ⟨y, hy⟩ := hx
  rw [Algebra.smul_def, map_mul, map_pow, map_pow] at hy
  change P.t ^ (m - B.w i) * P.l x = _ at hy
  apply B.reduced i x y
  apply mul_left_cancel₀ (pow_ne_zero (m - B.w i) P.t_ne)
  rw [mul_left_comm, hy, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm,
    ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]

/-- A weighted bound on the coordinates gives the corresponding pole bound. -/
lemma Reduced.mem_of_bound [Fintype ι] (B : P.Reduced ι) (v : ι → k[X]) (n : ℕ)
    (h : ∀ i, v i ≠ 0 → (v i).natDegree + B.w i ≤ n) :
    (∑ i, v i • B.b i) ∈ P.sections n := by
  apply Submodule.sum_mem
  intro i _
  by_cases hi : v i = 0
  · simp only [hi, zero_smul, zero_mem]
  · exact P.sections_mono (h i hi) (sections_smul (B.bound i) (v i))

end AffinePair

end Algebra.CurveCovers
