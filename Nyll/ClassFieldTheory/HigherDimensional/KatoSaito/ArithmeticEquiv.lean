/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ArithmeticGluing

/-! # Kato–Saito groups in dimension one over the ring of integers

The scalar subgroup of global sections corresponds to diagonal principal
divisors. Passing to the quotients identifies the arithmetic presentation
of the finite ray class group with the first relative Nisnevich
cohomology group. The comparison evaluates to the connecting homomorphism
on an actual divisor, in either direction. -/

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

/-- The arithmetic class of a global divisor section. -/
def arithmeticClass : Dₘ →+ Additive (ModulusClasses K I) :=
  (QuotientGroup.mk' (diag K I).range).toAdditive.comp (toModulusDivisors K I hI)

theorem arithmeticClass_apply (D : Dₘ) :
    (arithmeticClass K I hI D).toMul =
      QuotientGroup.mk (toModulusDivisors K I hI D).toMul := rfl

theorem arithmeticClass_surjective : Function.Surjective (arithmeticClass K I hI) := by
  intro c
  obtain ⟨d, hd⟩ := QuotientGroup.mk_surjective c.toMul
  obtain ⟨D, hD⟩ := toModulusDivisors_surjective K I hI (Additive.ofMul d)
  refine ⟨D, Additive.toMul.injective ?_⟩
  rw [arithmeticClass_apply, hD]
  exact hd

/-- A cohomological divisor represents the trivial arithmetic class if
and only if it comes from a global rational function. -/
theorem arithmeticClass_eq_zero_iff (D : Dₘ) :
    arithmeticClass K I hI D = 0 ↔ ∃ t, globalPrincipal η (J I) t = D := by
  change (arithmeticClass K I hI D).toMul = 1 ↔ _
  rw [arithmeticClass_apply, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨globalRational η (Additive.ofMul a), toModulusDivisors_injective K I hI ?_⟩
    change toModulusDivisors K I hI (P (Additive.ofMul a)) = _
    rw [toModulusDivisors_scalar]
    exact Additive.toMul.injective ha
  · rintro ⟨t, rfl⟩
    obtain ⟨a, rfl⟩ := (globalRational η).surjective t
    refine ⟨a.toMul, ?_⟩
    change _ = (toModulusDivisors K I hI (P a)).toMul
    rw [toModulusDivisors_scalar]
    rfl

/-- The arithmetic presentation of divisors modulo global scalars. -/
def arithmeticPresentation :
    divisorClasses η (J I) ≃+ Additive (ModulusClasses K I) :=
  (QuotientAddGroup.quotientAddEquivOfEq (show (globalPrincipal η (J I)).hom.range =
      (arithmeticClass K I hI).ker from AddSubgroup.ext fun D =>
        (arithmeticClass_eq_zero_iff K I hI D).symm)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (arithmeticClass_surjective K I hI))

/-- The finite-modulus arithmetic class group and the Kato–Saito
cohomology group at the associated ideal sheaf are canonically isomorphic. -/
def arithmeticEquiv : Additive (ModulusClasses K I) ≃+ Classes (J I) 1 :=
  (arithmeticPresentation K I hI).symm.trans (divisorClassesEquiv η (J I))

theorem arithmeticEquiv_arithmeticClass (D : Dₘ) :
    arithmeticEquiv K I hI (arithmeticClass K I hI D) = divisorBoundary η (J I) D := by
  change divisorClassesEquiv η (J I) ((arithmeticPresentation K I hI).symm
    (arithmeticPresentation K I hI (QuotientAddGroup.mk D))) = _
  rw [AddEquiv.symm_apply_apply, divisorClassesEquiv_mk]

theorem arithmeticEquiv_symm_divisorBoundary (D : Dₘ) :
    (arithmeticEquiv K I hI).symm (divisorBoundary η (J I) D) = arithmeticClass K I hI D :=
  (arithmeticEquiv K I hI).symm_apply_eq.mpr
    (arithmeticEquiv_arithmeticClass K I hI D).symm

theorem arithmeticEquiv_mk (d : modulusDivisors K I) :
    arithmeticEquiv K I hI (Additive.ofMul (QuotientGroup.mk d)) =
      divisorBoundary η (J I) ((arithmeticDivisorEquiv K I hI).symm (Additive.ofMul d)) := by
  rw [← arithmeticEquiv_arithmeticClass K I hI]
  refine congrArg (arithmeticEquiv K I hI) ?_
  apply Additive.toMul.injective
  rw [arithmeticClass_apply]
  exact (congrArg (fun c : Additive (modulusDivisors K I) =>
    (QuotientGroup.mk c.toMul : ModulusClasses K I))
    ((arithmeticDivisorEquiv K I hI).apply_symm_apply (Additive.ofMul d))).symm

end HigherDimensionalClassFieldTheory.KatoSaito
