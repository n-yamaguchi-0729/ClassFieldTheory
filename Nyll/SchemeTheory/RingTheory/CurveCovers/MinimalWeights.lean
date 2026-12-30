/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.AffinePair
public import Nyll.SchemeTheory.RingTheory.CurveCovers.BasisPivot

/-! # Minimal bases on the affine line

We minimize the sum of the pole bounds of the basis vectors. A unit pivot
can therefore never lower the weight of a basis vector.
-/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k S T F : Type*} [Field k] [CommRing S] [CommRing T] [Field F]
  [Algebra k S] [Algebra k T] [Algebra k F] [Algebra k[X] S] [Algebra k[X] T]
  [IsScalarTower k k[X] S] [IsScalarTower k k[X] T]

namespace AffinePair

variable (P : AffinePair k S T F)
variable {ι : Type*}


omit [IsScalarTower k k[X] S] [IsScalarTower k k[X] T] in
section

/-- An affine basis with pole bounds which cannot be improved by a unit pivot. -/
structure Reduced (ι : Type*) where
  /-- Free polynomial basis on the first chart. -/
  b : Module.Basis ι k[X] S
  /-- Pole bounds with respect to the fibre at infinity. -/
  w : ι → ℕ
  /-- The sections satisfy their pole bounds. -/
  bound (i : ι) : b i ∈ P.sections (w i)
  /-- A pivot cannot lower a weight, even when the initial weight is zero. -/
  reduced (i : ι) (x : S) (y : T) : P.t * P.l x = P.t ^ w i * P.r y →
    ¬ IsUnit (b.repr x i)

/-- A minimal basis exists by well-ordering of the total pole bound. -/
theorem exists_reduced [Finite ι] (b₀ : Module.Basis ι k[X] S) :
    ∃ B : P.Reduced ι, ∀ b : Module.Basis ι k[X] S, (∀ i, b i ∈ P.sections (B.w i)) →
      ∃ D : P.Reduced ι, D.b = b ∧ D.w = B.w := by
  classical
  let := Fintype.ofFinite ι
  let good : ℕ → Prop := fun n ↦ ∃ (b : Module.Basis ι k[X] S) (w : ι → ℕ),
    (∀ i, b i ∈ P.sections (w i)) ∧ ∑ i, w i = n
  have hg : ∃ n, good n := by
    choose w y hy using fun i ↦ P.clear_l (b₀ i)
    exact ⟨_, b₀, w, fun i ↦ ⟨y i, hy i⟩, rfl⟩
  obtain ⟨b, w, hw, he⟩ := Nat.find_spec hg
  suffices hr : ∀ b : Module.Basis ι k[X] S, (∀ i, b i ∈ P.sections (w i)) →
      ∀ i x y, P.t * P.l x = P.t ^ w i * P.r y → ¬ IsUnit (b.repr x i) by
    exact ⟨⟨b, w, hw, hr b hw⟩, fun e h ↦ ⟨⟨e, w, h, hr e h⟩, rfl, rfl⟩⟩
  clear hw b
  intro b hw i x y hxy hu
  have hi : 0 < w i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero, one_mul] at hxy
    have hx := P.neg x y hxy
    simp only [hx, map_zero, zero_apply, isUnit_zero_iff, zero_ne_one] at hu
  obtain ⟨e, hei, hej⟩ := basis_pivot b i x hu
  let v := Function.update w i (w i - 1)
  have hlt : ∑ j, v j < Nat.find hg := by
    rw [← he]
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hij : j = i
      · simp only [hij, Function.update_self, tsub_le_iff_right, le_add_iff_nonneg_right, zero_le,
          v]
      · simp only [ne_eq, hij, not_false_eq_true, Function.update_of_ne, Std.le_refl, v]
    · exact ⟨i, Finset.mem_univ i, by
        simp only [Function.update_self, Order.lt_one_iff, Nat.sub_lt hi, v]⟩
  apply Nat.find_min hg hlt
  refine ⟨e, v, ?_, rfl⟩
  intro j
  by_cases hij : j = i
  · rw [hij, hei, show v i = w i - 1 from Function.update_self ..]
    refine ⟨y, mul_left_cancel₀ P.t_ne ?_⟩
    rw [hxy, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hi]
  · simpa [v, hij, hej j hij] using hw j

end

end AffinePair

end Algebra.CurveCovers
