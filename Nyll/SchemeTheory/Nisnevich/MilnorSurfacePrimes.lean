/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceOrder
public import Mathlib.RingTheory.Ideal.UFD

/-! # Prime elements and prime divisors

In a factorial ring each prime divisor has a prime generator. Its image
in the corresponding localization is a uniformizer. No choice of
associated representatives is fixed.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- The height-one prime defined by a prime element. -/
def primeDivisor {x : R} (hx : Prime x) : HeightOnePrime R :=
  ⟨⟨Ideal.span {x}, (Ideal.span_singleton_prime hx.ne_zero).mpr hx⟩,
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr hx.ne_zero) hx.not_isUnit⟩

@[simp]
theorem primeDivisor_asIdeal {x : R} (hx : Prime x) :
    (primeDivisor hx).val.asIdeal = Ideal.span {x} := rfl

theorem primeDivisor_mem {x : R} (hx : Prime x) :
    x ∈ (primeDivisor hx).val.asIdeal := Ideal.mem_span_singleton_self x

theorem primeDivisor_eq_iff {x : R} (hx : Prime x) (p : HeightOnePrime R) :
    primeDivisor hx = p ↔ x ∈ p.val.asIdeal := by
  constructor
  · rintro rfl
    exact primeDivisor_mem hx
  · intro hm
    exact Subtype.ext (PrimeSpectrum.ext
      (Ideal.eq_span_singleton_of_height_eq_one p.property hm hx).symm)

theorem primeDivisor_ne_iff {x : R} (hx : Prime x) (p : HeightOnePrime R) :
    primeDivisor hx ≠ p ↔ x ∉ p.val.asIdeal := (primeDivisor_eq_iff hx p).not

theorem exists_primeDivisor [UniqueFactorizationMonoid R] (p : HeightOnePrime R) :
    ∃ (x : R) (hx : Prime x), primeDivisor hx = p := by
  obtain ⟨x, hmem, hx⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot p.val.isPrime
    (Ideal.ne_bot_of_height_eq_one p.property)
  exact ⟨x, hx, (primeDivisor_eq_iff hx p).mpr hmem⟩

theorem primeDivisor_uniformizer [IsIntegrallyClosed R] {x : R} (hx : Prime x) :
    Irreducible (algebraMap R (At (primeDivisor hx)) x) := by
  let : IsDiscreteValuationRing (At (primeDivisor hx)) := dvr _
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
    ← IsLocalization.AtPrime.map_eq_maximalIdeal (primeDivisor hx).val.asIdeal]
  change Ideal.map (algebraMap R (At (primeDivisor hx))) (Ideal.span {x}) = _
  rw [Ideal.map_span, Set.image_singleton]

end AlgebraicGeometry.RingMilnor.Surface
