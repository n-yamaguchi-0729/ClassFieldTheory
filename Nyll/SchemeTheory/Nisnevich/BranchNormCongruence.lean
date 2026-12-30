/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.BranchNormSeparation

/-! # A congruence for the norm at a pointed factor

To approximate a nonunit scalar up to a principal unit, one needs
precision given by the scalar times the modulus. Applying the
determinant calculation at this higher precision controls both
the chosen factor and its norm up to the same principal units. -/

@[expose] public section

noncomputable section

universe u

open scoped nonZeroDivisors
open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.BranchNorm

open Module Algebra

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (T : MaximalSpectrum S → Type u) [∀ p, CommRing (T p)] [∀ p, Algebra S (T p)]
    [∀ p, IsLocalization.AtPrime (T p) p.asIdeal]
    [∀ p, Algebra R (T p)] [∀ p, IsScalarTower R S (T p)]
    [∀ p, IsDomain (T p)] [∀ p, IsDiscreteValuationRing (T p)]
    [IsDomain R] [IsDiscreteValuationRing R] [Module.Finite R S] [Module.Free R S]
    [Finite (MaximalSpectrum S)] [∀ p, IsLocalHom (algebraMap R (T p))]
    (hinj : ∀ p, Function.Injective (algebraMap R (T p)))
    (I : Ideal R) (hi : I ≠ ⊥) (ho : I ≠ ⊤)
    (p : MaximalSpectrum S)
    (hm : (maximalIdeal R).map (algebraMap R (T p)) = maximalIdeal (T p))
    (hs : Function.Surjective (ResidueField.map (algebraMap R (T p))))

local notation "J" q:max => I.map (algebraMap R (T q))

theorem exists_unit_of_difference {A : Type u} [CommRing A] [IsLocalRing A]
    (M : Ideal A) (h : M ≠ ⊤) (z : A) (hz : z - 1 ∈ M) :
    ∃ u : Aˣ, (u : A) - 1 ∈ M ∧ z = u := by
  have hu := isUnit_of_mem_nonunits_one_sub_self z
    (show 1 - z ∈ maximalIdeal A by rw [← neg_sub]; exact le_maximalIdeal h (M.neg_mem hz))
  exact ⟨hu.unit, hz, rfl⟩

theorem exists_unit_of_scaled_difference {A : Type u} [CommRing A] [IsLocalRing A]
    (M : Ideal A) (h : M ≠ ⊤) (a z : A) (hz : z - a ∈ Ideal.span {a} * M) :
    ∃ u : Aˣ, (u : A) - 1 ∈ M ∧ z = a * u := by
  obtain ⟨t, ht, e⟩ := Ideal.mem_span_singleton_mul.mp hz
  obtain ⟨u, hu, he⟩ :=
    exists_unit_of_difference M h (1 + t) (by rw [add_sub_cancel_left]; exact ht)
  exact ⟨u, hu, by rw [← he, mul_add, mul_one, e, add_sub_cancel]⟩

include hi ho hinj hm hs in
theorem exists_single_factor_units (a : R) (ha : a ≠ 0) :
    ∃ w : S,
      (∃ u : (T p)ˣ, (u : T p) - 1 ∈ J p ∧
        algebraMap S (T p) w = algebraMap R (T p) a * u) ∧
      (∀ q ≠ p, ∃ v : (T q)ˣ, (v : T q) - 1 ∈ J q ∧ algebraMap S (T q) w = v) ∧
      (∃ u : Rˣ, (u : R) - 1 ∈ I ∧ norm R w = a * u) := by
  have hJ (q) : J q ≠ ⊤ :=
    ((Ideal.map_mono (le_maximalIdeal ho)).trans_lt (map_maximalIdeal_lt_top _)).ne
  let M := Ideal.span {a} * I
  have hM : M ≠ ⊥ := mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr ha) hi
  obtain ⟨w, hw, he⟩ := exists_single_factor T hinj M hM p a
  refine ⟨w, ?_, ?_, exists_unit_of_scaled_difference I ho a (norm R w)
    (norm_single_unramified T hinj M hM p hm hs w a hw he)⟩
  · rw [show M = Ideal.span {a} * I from rfl, Ideal.map_mul, Ideal.map_span,
      Set.image_singleton] at hw
    exact exists_unit_of_scaled_difference (J p) (hJ p) _ _ hw
  · intro q hq
    exact exists_unit_of_difference (J q) (hJ q) _
      (Ideal.map_mono (show M ≤ I from Ideal.mul_le_right) (he q hq))

end AlgebraicGeometry.RingMilnor.BranchNorm
