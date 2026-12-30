/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.HorizontalModulus
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ModulusOrder
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ConductorDifferentLocalization

/-! # Intersection multiplicities and the exponents of a horizontal ray modulus

At a finite prime the stalk of the ideal sheaf is the localization of the
corresponding ideal. Its order therefore agrees with the finite exponent
of the ray modulus, including at primes where the exponent vanishes.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsDedekindDomain IsLocalRing
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.KatoSaito

open Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

local notation "D" => Spec (CommRingCat.of (𝓞 K))

/-- The finite prime as a point of the complete arithmetic curve. -/
def integerPrime : D := (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 K))

/-- The valuation ring structure of the scheme stalk at a finite prime. -/
theorem isDiscreteValuationRing_integerPrime :
    IsDiscreteValuationRing ((D).presheaf.stalk (integerPrime K v)) := by
  let R := (D).presheaf.stalk (integerPrime K v)
  let : Algebra (𝓞 K) R := StructureSheaf.stalkAlgebra (𝓞 K) (integerPrime K v)
  have : IsLocalization.AtPrime R v.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (𝓞 K) (integerPrime K v)
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (𝓞 K) v.ne_bot R

/-- Localization turns the nonzero ideal giving a ray modulus into
the corresponding power of the maximal ideal of the scheme stalk. -/
theorem stalkIdeal_integerIdeal (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (specIdealSheafOrderIso (𝓞 K) I).stalkIdeal (integerPrime K v) =
      maximalIdeal ((D).presheaf.stalk (integerPrime K v)) ^ (rayModulus K I).finitePart v := by
  let R := (D).presheaf.stalk (integerPrime K v)
  let : Algebra (𝓞 K) R := StructureSheaf.stalkAlgebra (𝓞 K) (integerPrime K v)
  have : IsLocalization.AtPrime R v.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (𝓞 K) (integerPrime K v)
  rw [Scheme.IdealSheafData.stalkIdeal_eq_map_ideal _ _ ⟨⊤, isAffineOpen_top _⟩ trivial,
    specIdealSheafOrderIso_apply, ideal_specIdealSheaf_top, Ideal.map_map,
    rayModulus_finitePart]
  exact GlobalClassFieldTheory.GlobalClassFields.map_ideal_eq_maximalIdeal_pow_multiplicity
    (algebraMap (𝓞 K) R) v I hI (IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal R)
    (IsLocalization.AtPrime.under_maximalIdeal R v.asIdeal)

variable {X T : Scheme.{u}} (U : X.Opens)
    [Nonempty T] (j : T ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (g : Spec (.of (𝓞 K)) ⟶ X) (hg : g ⁻¹ᵁ U = j.opensRange)

/-- The boundary ideal pulled back from the compactification has
the same local order as its arithmetic ray exponent. -/
theorem horizontalModulus_orderAt (I : Modulus U) :
    letI := isDiscreteValuationRing_integerPrime K v
    (rayModulus K (horizontalModulus U K j g hg I).val).finitePart v =
      (curveModulus U j.opensRange g hg I).orderAt (Set.range_nonempty j)
        (integerPrime K v) := by
  have := isDiscreteValuationRing_integerPrime K v
  symm
  apply ((curveModulus U j.opensRange g hg I).orderAt_eq_iff (Set.range_nonempty j)
    (integerPrime K v) _).mpr
  rw [curveModulus_val, ← horizontalModulus_sheaf U K j g hg I]
  exact stalkIdeal_integerIdeal K v _ (horizontalModulus U K j g hg I).property.1

end HigherDimensionalClassFieldTheory.KatoSaito
