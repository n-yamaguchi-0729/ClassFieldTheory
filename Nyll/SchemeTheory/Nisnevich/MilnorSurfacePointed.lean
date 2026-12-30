/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceMoving

/-! # Approximation in the local ring of a pointed unramified chart

Surjectivity on residue fields and extension of the maximal ideal suffice
for approximation to every finite order, in any dimension. -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.Surface

variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B) [IsLocalHom f] (h : Function.Surjective (ResidueField.map f))

include h in
theorem exists_pointed_lift (b : B) : ∃ a : A, f a - b ∈ maximalIdeal B := by
  obtain ⟨x, hx⟩ := h (residue B b)
  obtain ⟨a, rfl⟩ := residue_surjective x
  rw [ResidueField.map_residue] at hx
  exact ⟨a, (residue_eq_zero_iff _).mp (by rw [map_sub, hx, sub_self])⟩

include h in
theorem exists_pointed_lift_mem (I : Ideal A) {b : B} (hb : b ∈ I.map f) :
    ∃ a ∈ I, f a - b ∈ I.map f * maximalIdeal B := by
  change b ∈ Submodule.span B (f '' (I : Set A)) at hb
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨a, ha, by rw [sub_self]; exact Ideal.zero_mem _⟩
  | zero => exact ⟨0, I.zero_mem, by rw [map_zero, sub_self]; exact Ideal.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hby⟩ := hy
    exact ⟨a + b, I.add_mem ha hb, by
      rw [map_add, add_sub_add_comm]
      exact Ideal.add_mem _ hax hby⟩
  | smul x y _ hy =>
    obtain ⟨a, ha, hey⟩ := hy
    obtain ⟨b, hex⟩ := exists_pointed_lift f h x
    refine ⟨a * b, I.mul_mem_right _ ha, ?_⟩
    have e : f (a * b) - x • y = f a * (f b - x) + (f a - y) * x := by
      rw [map_mul, smul_eq_mul, mul_sub, sub_mul, sub_add_sub_cancel, mul_comm y]
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul (Ideal.mem_map_of_mem f ha) hex)
      (Ideal.mul_mem_right _ _ hey)

include h in
theorem exists_pointed_approximation (hm : (maximalIdeal A).map f = maximalIdeal B)
    (n : ℕ) (b : B) : ∃ a : A, f a - b ∈ maximalIdeal B ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact ⟨0, Submodule.mem_top⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    rw [← hm, ← Ideal.map_pow] at ha
    obtain ⟨c, _, hc⟩ := exists_pointed_lift_mem f h _ ha
    rw [Ideal.map_pow, hm, ← pow_succ] at hc
    refine ⟨a - c, ?_⟩
    rw [map_sub, sub_right_comm, ← neg_sub (f c)]
    exact Submodule.neg_mem _ hc

end AlgebraicGeometry.RingMilnor.Surface
