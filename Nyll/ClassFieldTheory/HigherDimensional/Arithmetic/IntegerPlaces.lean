/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.FiniteArtin
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.FinitePlaceContraction
public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.PrimeContractions
public import Mathlib.NumberTheory.RamificationInertia.Unramified

/-! # Testing the arithmetic kernel on the spectrum of the integers -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

local notation "V" => HeightOneSpectrum (𝓞 K)
local notation "Ω" => SeparableClosure K

/-- The primes belonging to a region of the spectrum of the integers. -/
def places (S : Set (PrimeSpectrum (𝓞 K))) : Set V :=
  { v | (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 K)) ∈ S }

/-- The generic point is unramified. At all other points the condition on
primes is exactly the global norm test on interior units. -/
theorem unitKernel_le_iff_primes (S : Set (PrimeSpectrum (𝓞 K)))
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsAbelianGalois K E] [NumberField E] :
    unitKernel K (places K S) ≤ E.fixingSubgroup ↔
      ∀ y : PrimeSpectrum (𝓞 E), PrimeSpectrum.comap (algebraMap (𝓞 K) (𝓞 E)) y ∈ S →
        Algebra.IsUnramifiedAt (𝓞 K) y.asIdeal := by
  rw [← E.restrictNormalHom_ker, unitKernel_le_iff]
  constructor
  · intro h y hy
    by_cases h0 : y.asIdeal = ⊥
    · have he : y = ⟨⊥, inferInstance⟩ := PrimeSpectrum.ext h0
      rw [he]
      exact Algebra.isUnramifiedAt_bot
    let w : HeightOneSpectrum (𝓞 E) := ⟨y.asIdeal, y.isPrime, h0⟩
    exact h (finitePlaceBelow (K := K) w) hy w ⟨rfl⟩
  · intro h v hv w hw
    apply h ⟨w.asIdeal, w.isPrime⟩
    have he : PrimeSpectrum.comap (algebraMap (𝓞 K) (𝓞 E)) ⟨w.asIdeal, w.isPrime⟩ =
        ⟨v.asIdeal, v.isPrime⟩ := PrimeSpectrum.ext hw.over.symm
    rw [he]
    exact hv

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
