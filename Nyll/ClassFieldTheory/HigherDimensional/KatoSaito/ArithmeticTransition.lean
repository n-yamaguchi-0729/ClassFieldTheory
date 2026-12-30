/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ArithmeticEquiv
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusTransition

/-! # Naturality of the arithmetic comparison in the modulus -/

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

variable {L : Ideal (𝓞 K)} (h : I ≤ L) (hL : L ≠ ⊥)

omit [NumberField K] in
theorem relaxDivisors_scalar (a : Additive Kˣ) :
    (relaxDivisors η ((J).monotone h)).hom.app (op T) (P a) = scalarDivisor η (J L) T a := by
  change ((principal η (J I) ≫ relaxDivisors η ((J).monotone h)).hom.app (op T))
    (rationalSection η T a) = _
  rw [principal_relaxDivisors]
  rfl

theorem localValue_relax (D : Dₘ) (v : V) :
    localValue K L hL ((relaxDivisors η ((J).monotone h)).hom.app (op T) D) v =
      mapModulusLocal K I h hI v (localValue K I hI D v) := by
  obtain ⟨a, ha⟩ := Affine.exists_scalar_at_closedPoint R K I hI v.asIdeal v.ne_bot D
  rw [(localValue_eq_mk_iff K I hI D v a).mpr ha, mapModulusLocal_mk,
    localValue_eq_mk_iff K L hL _ v a, ← relaxDivisors_scalar K I h a]
  exact ha.map (relaxDivisors η ((J).monotone h))

theorem toModulusDivisors_relax (D : Dₘ) :
    (toModulusDivisors K L hL ((relaxDivisors η ((J).monotone h)).hom.app (op T) D)).toMul =
      mapModulusDivisors K I h hI (toModulusDivisors K I hI D).toMul := by
  apply Subtype.ext
  funext v
  exact localValue_relax K I hI h hL D v

theorem arithmeticClass_relax (D : Dₘ) :
    (arithmeticClass K L hL ((relaxDivisors η ((J).monotone h)).hom.app (op T) D)).toMul =
      mapModulusClasses K I h hI (arithmeticClass K I hI D).toMul := by
  rw [arithmeticClass_apply, toModulusDivisors_relax K I hI h hL, arithmeticClass_apply,
    mapModulusClasses_mk]

/-- Relaxing a modulus commutes with passage from the arithmetic
quotient to relative Nisnevich cohomology. -/
theorem transition_arithmeticEquiv (a : Additive (ModulusClasses K I)) :
    transition ((J).monotone h) 1 (arithmeticEquiv K I hI a) =
      arithmeticEquiv K L hL (Additive.ofMul (mapModulusClasses K I h hI a.toMul)) := by
  obtain ⟨D, rfl⟩ := arithmeticClass_surjective K I hI a
  rw [arithmeticEquiv_arithmeticClass, transition_divisorBoundary,
    ← arithmeticClass_relax K I hI h hL, ofMul_toMul, arithmeticEquiv_arithmeticClass]

/-- Inverse naturality, from the Kato–Saito groups to the arithmetic
quotients. -/
theorem arithmeticEquiv_symm_transition (c : Classes (J I) 1) :
    ((arithmeticEquiv K L hL).symm (transition ((J).monotone h) 1 c)).toMul =
      mapModulusClasses K I h hI ((arithmeticEquiv K I hI).symm c).toMul := by
  obtain ⟨a, rfl⟩ := (arithmeticEquiv K I hI).surjective c
  rw [transition_arithmeticEquiv K I hI h hL, AddEquiv.symm_apply_apply,
    AddEquiv.symm_apply_apply]
  rfl

end HigherDimensionalClassFieldTheory.KatoSaito
