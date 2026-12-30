/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ArithmeticEquiv

/-! # The divisor section determined by a single finite prime -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich IsDedekindDomain
open HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.KatoSaito

variable (K : Type u) [Field K] [NumberField K] (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)

local notation "R" => 𝓞 K
local notation "V" => HeightOneSpectrum R
local notation "ξ" v:max => PrimeSpectrum.mk (HeightOneSpectrum.asIdeal v)
  (HeightOneSpectrum.isPrime v)
local notation "X" => Spec (CommRingCat.of R)
local notation "T" => baseObject X
local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap R K))
local notation "J" => specIdealSheafOrderIso R
local notation "F" => divisorSheaf η (J I)
local notation "P" => scalarDivisor η (J I) T
local notation "Dₘ" => globalDivisors η (J I)
local notation "A" v:max => Kˣ ⧸ congruenceAt K I v

attribute [local instance] Affine.dominant_spec_fraction

attribute [local instance] dominant_fraction

/-- Local class at one prime, with zero section at all other primes. -/
def integerPointSection (v : V) (a : Kˣ) : Dₘ :=
  (arithmeticDivisorEquiv K I hI).symm
    (Additive.ofMul (modulusPoint K I v (QuotientGroup.mk a)))

theorem integerSection_germs (v : V) (a : Kˣ) :
    let B := integerPointSection K I hI v a
    (∀ z : X, z ≠ ξ v → AgreeAtPoint F z B 0) ∧ AgreeAtPoint F (ξ v) B (P (Additive.ofMul a)) := by
  intro B
  have e : (toModulusDivisors K I hI B).toMul = modulusPoint K I v (QuotientGroup.mk a) :=
    congrArg Additive.toMul ((arithmeticDivisorEquiv K I hI).apply_symm_apply _)
  constructor
  · intro z hz
    by_cases h : z.asIdeal = ⊥
    · have t : z = (⊥ : PrimeSpectrum R) := PrimeSpectrum.ext h
      exact t.symm ▸ divisor_zero_generic K I hI B
    let w : V := ⟨z.asIdeal, z.isPrime, h⟩
    have hv : w ≠ v := fun he => hz (congrArg (fun u : V => ξ u) he)
    exact (localValue_eq_one_iff K I hI B w).mp
      ((congrArg (modulusAt K I w) e).trans
        (modulusAt_point_of_ne K I hv (QuotientGroup.mk a)))
  · exact (localValue_eq_mk_iff K I hI B v (Additive.ofMul a)).mp
      ((congrArg (modulusAt K I v) e).trans (modulusAt_point K I v (QuotientGroup.mk a)))

end HigherDimensionalClassFieldTheory.KatoSaito
