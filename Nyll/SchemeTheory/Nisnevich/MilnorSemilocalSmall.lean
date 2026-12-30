/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSemilocalComplement

/-! # Clearing denominators at finitely many valuations -/

@[expose] public section

noncomputable section

universe u v w

open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.DVR

section One

variable (R F : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F]

theorem exists_small_multiple (I : Ideal R) (hI : I ≠ ⊥) (v : Fˣ) :
    ∃ d : Fˣ, ∀ t : Fˣ, t / d ∈ principal F (⊤ : Ideal R) →
      (∃ b : Fˣ, (b : F) + t = 1 ∧ b ∈ principal F I) ∧
      ∃ b : Fˣ, (b : F) + ↑(v * t) = 1 ∧ b ∈ principal F I := by
  obtain ⟨r, s, hs, he⟩ := IsFractionRing.div_surjective R (v : F)
  obtain ⟨p, hp⟩ := Submodule.nonzero_mem_of_bot_lt
    (bot_lt_iff_ne_bot.mpr (maximal_mul_ne_bot hI))
  let π := p.val
  have hπ : π ≠ 0 := fun he => hp (Subtype.ext he)
  let f := algebraMap R F
  have hs0 : f s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (nonZeroDivisors.ne_zero hs)
  have hπ0 : f π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hπ
  let d := Units.mk0 (f s * f π) (mul_ne_zero hs0 hπ0)
  refine ⟨d, fun t ht => ?_⟩
  obtain ⟨u, _, hu⟩ := (mem_principal _ _ _).mp ht
  have hu' : (t : F) = f u * (f s * f π) := by
    rw [Units.val_div_eq_div_val] at hu
    exact ((eq_div_iff d.ne_zero).mp hu).symm
  have h (a : R) : ∃ b : Fˣ, (b : F) + f u * (f a * f π) = 1 ∧
      b ∈ principal F I := by
    have hb : IsUnit (1 - ↑u * (a * π)) := isUnit_of_mem_nonunits_one_sub_self _ (by
      rw [sub_sub_cancel]
      exact (maximalIdeal R).mul_mem_left _
        ((maximalIdeal R).mul_mem_left _ (Ideal.mul_le_left p.property)))
    refine ⟨unitInField R F hb.unit, ?_, (mem_principal _ _ _).mpr
      ⟨hb.unit, by
        rw [hb.unit_spec, sub_right_comm, sub_self, zero_sub]
        exact I.neg_mem (I.mul_mem_left _ (I.mul_mem_left _ (Ideal.mul_le_right p.property))), rfl⟩⟩
    change f (1 - ↑u * (a * π)) + _ = _
    rw [map_sub, map_one, map_mul, map_mul, sub_add_cancel]
  constructor
  · rw [hu']
    exact h s
  · have hv : (v : F) * f s = f r := (div_eq_iff hs0).mp he |>.symm
    rw [Units.val_mul, hu', mul_left_comm (v : F), ← mul_assoc (v : F), hv]
    exact h r

end One

variable {ι : Type v} [Finite ι] (A : ι → Type u) (F : Type u)
    [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)] [∀ i, IsDiscreteValuationRing (A i)]
    [Field F] [∀ i, Algebra (A i) F] [∀ i, IsFractionRing (A i) F]
    (hA : Pairwise fun i j =>
      ¬ (fractionDVF (A i) F).valuation.IsEquiv (fractionDVF (A j) F).valuation)

include hA in
/-- Write any fraction as the quotient of two entries with everywhere invertible
complements. Only the specified finite set of valuations is used. -/
theorem exists_quotient_small [Nonempty ι] (v : Fˣ) :
    ∃ a b c d : Fˣ, v = a / c ∧ (b : F) + a = 1 ∧ (d : F) + c = 1 ∧
      (∀ i, b ∈ principal F (⊤ : Ideal (A i))) ∧
      ∀ i, d ∈ principal F (⊤ : Ideal (A i)) := by
  choose r hr using fun i => exists_small_multiple (A i) F ⊤ top_ne_bot v
  obtain ⟨t, ht⟩ := exists_forall_div_mem_principal A F hA (fun _ => ⊤)
    (fun _ => top_ne_bot) r
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨⟨d, hd, _⟩, b, hb, _⟩ := hr i t (ht i)
  refine ⟨v * t, b, t, d, (mul_div_cancel_right _ _).symm, hb, hd, fun j => ?_, fun j => ?_⟩
  · obtain ⟨b', hb', h⟩ := (hr j t (ht j)).2
    rwa [show b = b' from Units.ext (add_right_cancel (hb.trans hb'.symm))]
  · obtain ⟨d', hd', h⟩ := (hr j t (ht j)).1
    rwa [show d = d' from Units.ext (add_right_cancel (hd.trans hd'.symm))]

end AlgebraicGeometry.RingMilnor.DVR
