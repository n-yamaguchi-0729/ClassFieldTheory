/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ArithmeticGerms
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.GenericRepresentative
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.IntegerOpen

/-! # The divisor homomorphism to the direct sum over finite places -/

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

include hI in
theorem divisor_zero_generic (D : Dₘ) : AgreeAtPoint F (⊥ : PrimeSpectrum R) D 0 := by
  obtain ⟨U, hU, a, h⟩ := exists_scalar_on_dense_open η (J I) D
  rw [genericPoint_eq_bot_of_affine] at hU
  exact (h _ hU).trans (Affine.scalar_zero_generic R K I hI a)

/-- The only possible nonzero values are outside the dense open of
scalar representation or in the support of that scalar's divisor. -/
theorem finite_localValue_support (D : Dₘ) : {v | localValue K I hI D v ≠ 1}.Finite := by
  obtain ⟨U, hU, a, h⟩ := exists_scalar_on_dense_open η (J I) D
  have : Nonempty U.toScheme := ⟨⟨genericPoint X, hU⟩⟩
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  refine ((finite_missing_places K U.ι).union (finite_notMem_congruenceAt K I a.toMul)).subset ?_
  intro v hv
  by_contra he
  obtain ⟨hx, ha⟩ := not_or.mp he
  have hx' : (ξ v) ∈ U := by
    have hx' : ξ v ∈ Set.range U.ι := not_not.mp hx
    rwa [Scheme.Opens.range_ι] at hx'
  apply hv
  exact (localValue_eq_one_iff K I hI D v).mpr
    ((h _ hx').trans ((scalar_zero_at_iff K I hI v a).mpr (not_not.mp ha)))

/-- Send a global divisor section to its finitely supported family of
congruence classes. -/
def toModulusDivisors : Dₘ →+ Additive (modulusDivisors K I) where
  toFun D := Additive.ofMul ⟨localValue K I hI D, finite_localValue_support K I hI D⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    funext v
    exact (localValue_eq_one_iff K I hI _ v).mpr (AgreeAt.of_eq rfl)
  map_add' D E := by
    apply Additive.toMul.injective
    apply Subtype.ext
    funext v
    exact localValue_add K I hI D E v

theorem toModulusDivisors_apply (D : Dₘ) (v : V) :
    (toModulusDivisors K I hI D).toMul.val v = localValue K I hI D v := rfl

theorem toModulusDivisors_scalar (a : Additive Kˣ) :
    toModulusDivisors K I hI (P a) = Additive.ofMul (diag K I a.toMul) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  funext v
  exact localValue_scalar K I hI a v

theorem toModulusDivisors_injective : Function.Injective (toModulusDivisors K I hI) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro D hD
  apply sections_ext_at_residueFields
  intro x
  by_cases hx : x.asIdeal = ⊥
  · have e : x = (⊥ : PrimeSpectrum R) := PrimeSpectrum.ext hx
    exact e.symm ▸ divisor_zero_generic K I hI D
  · let v : V := ⟨x.asIdeal, x.isPrime, hx⟩
    exact (localValue_eq_one_iff K I hI D v).mp
      (congrArg (fun c : Additive (modulusDivisors K I) => c.toMul.val v) hD)

end HigherDimensionalClassFieldTheory.KatoSaito
