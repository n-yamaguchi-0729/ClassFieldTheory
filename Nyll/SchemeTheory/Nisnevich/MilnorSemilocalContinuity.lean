/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSemilocalSmall
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceFieldPair

/-! # Continuity in one variable of a semilocal symbol -/

@[expose] public section

noncomputable section

universe u v w

open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.DVR

open Surface

variable {ι : Type v} [Finite ι] (A : ι → Type u) (F : Type u)
    [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)] [∀ i, IsDiscreteValuationRing (A i)]
    [Field F] [∀ i, Algebra (A i) F] [∀ i, IsFractionRing (A i) F]
    (hA : Pairwise fun i j =>
      ¬ (fractionDVF (A i) F).valuation.IsEquiv (fractionDVF (A j) F).valuation)

variable (I : ∀ i, Ideal (A i)) (hI : ∀ i, I i ≠ ⊥)
    {C : Type w} [AddCommGroup C] (φ : K F 2 →+ C)
    (hφ : ∀ u v : Fˣ, (∀ i, u ∈ principal F (I i)) →
      (∀ i, v ∈ principal F (⊤ : Ideal (A i))) → φ (fieldPair u v) = 0)

omit [Finite ι] in
include hI hφ in
/-- A symbol with a fixed entry having invertible complement is continuous by
applying the Steinberg relation before and after varying the complement. -/
theorem exists_fixed_depth_of_complement (a b : Fˣ) (hab : (b : F) + a = 1)
    (hb : ∀ i, b ∈ principal F (⊤ : Ideal (A i))) :
    ∃ J : ∀ i, Ideal (A i), (∀ i, J i ≠ ⊥) ∧ (∀ i, J i ≤ I i) ∧
      ∀ u : Fˣ, (∀ i, u ∈ principal F (J i)) → φ (fieldPair u a) = 0 := by
  by_cases hi : Nonempty ι
  · choose J hJ hle hc using fun i => exists_complement_depth (I i) (hI i) b a hab
    refine ⟨J, hJ, hle, fun u hu => ?_⟩
    have h (i : ι) := hc i (u * b) (by rw [mul_div_cancel_right]; exact hu i)
    obtain ⟨i⟩ := hi
    obtain ⟨y, hy, _⟩ := h i
    have hy' (j : ι) : y / a ∈ principal F (I j) := by
      obtain ⟨z, hz, he⟩ := h j
      rwa [show y = z from Units.ext (add_left_cancel (hy.trans hz.symm))]
    have hu' (j : ι) : u * b ∈ principal F (⊤ : Ideal (A j)) :=
      Subgroup.mul_mem _ (principal_mono F le_top (hu j)) (hb j)
    have he := hφ (y / a) (u * b) hy' hu'
    rw [fieldPair_swap, fieldPair_div_right, fieldPair_steinberg _ _ hy,
      fieldPair_mul_left, fieldPair_steinberg _ _ hab, add_zero, zero_sub, neg_neg] at he
    exact he
  · exact ⟨I, hI, fun _ => le_rfl, fun u hu => hφ u a hu fun j => (hi ⟨j⟩).elim⟩

include hA hI hφ in
/-- Any fixed entry can be written as a quotient of two entries with
invertible complements. -/
theorem exists_fixed_depth (v : Fˣ) :
    ∃ J : ∀ i, Ideal (A i), (∀ i, J i ≠ ⊥) ∧ (∀ i, J i ≤ I i) ∧
      ∀ u : Fˣ, (∀ i, u ∈ principal F (J i)) → φ (fieldPair u v) = 0 := by
  by_cases hi : Nonempty ι
  · obtain ⟨a, b, c, d, hv, ha, hc, hb, hd⟩ := exists_quotient_small A F hA v
    obtain ⟨J, hJ, hle, h⟩ :=
      exists_fixed_depth_of_complement A F I hI φ hφ a b ha hb
    obtain ⟨L, hL, _, h'⟩ :=
      exists_fixed_depth_of_complement A F I hI φ hφ c d hc hd
    refine ⟨fun i => J i * L i, fun i => Ideal.mul_eq_bot.not.mpr
      (not_or.mpr ⟨hJ i, hL i⟩), fun i => Ideal.mul_le_left.trans (hle i), fun u hu => ?_⟩
    rw [hv, fieldPair_div_right, map_sub, h u (fun i => principal_mono F
      Ideal.mul_le_left (hu i)), h' u (fun i => principal_mono F Ideal.mul_le_right (hu i)),
      sub_zero]
  · exact ⟨I, hI, fun _ => le_rfl, fun u hu => hφ u v hu fun j => (hi ⟨j⟩).elim⟩

end AlgebraicGeometry.RingMilnor.DVR
