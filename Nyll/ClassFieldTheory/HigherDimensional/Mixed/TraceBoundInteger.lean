/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.HorizontalModulusOrder
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLocalization
import Mathlib.RingTheory.Localization.AsSubring
import Nyll.ValuedFieldTheory.Valuation.Completion.AdicCompletion

/-! # The stalk of a number ring in the completed local field

The canonical map to the valuation ring preserves all orders. Its
composition with the inclusion in the completion is the embedding of
the stalk into its original fraction field followed by completion.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsDedekindDomain IsLocalRing
open scoped NumberField WithZero

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito

variable (K : Type u) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

local notation "C" => Spec (CommRingCat.of (𝓞 K))

/-- The scheme stalk at the prime corresponding to a finite place. -/
abbrev integerStalk : CommRingCat.{u} := (C).presheaf.stalk (integerPrime K v)

local notation "S" => integerStalk K v
local notation "R" => v.adicCompletionIntegers K
local notation "E" => v.adicCompletion K

/-- The canonical fraction map of the local ring at a finite prime. -/
def integerStalkToField : S →+* K :=
  letI : Algebra (𝓞 K) S := StructureSheaf.stalkAlgebra (𝓞 K) (integerPrime K v)
  letI : IsLocalization.AtPrime S v.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (𝓞 K) (integerPrime K v)
  (Localization.mapToFractionRing K v.asIdeal.primeCompl S
    v.asIdeal.primeCompl_le_nonZeroDivisors).toRingHom

/-- This fraction map gives the usual generic point of the arithmetic curve. -/
theorem integerStalkToField_fromSpecStalk :
    Spec.map (CommRingCat.ofHom (integerStalkToField K v)) ≫
        (C).fromSpecStalk (integerPrime K v) =
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) := by
  let : Algebra (𝓞 K) S := StructureSheaf.stalkAlgebra (𝓞 K) (integerPrime K v)
  have : IsLocalization.AtPrime S v.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (𝓞 K) (integerPrime K v)
  erw [Spec.fromSpecStalk_eq', ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext
    (Localization.mapToFractionRing K v.asIdeal.primeCompl S
      v.asIdeal.primeCompl_le_nonZeroDivisors).comp_algebraMap)

/-- The order of a germ agrees with the valuation of its fraction. -/
theorem mem_integerStalk_pow_iff (n : ℕ) (a : S) :
    a ∈ maximalIdeal S ^ n ↔
      v.valuation K (integerStalkToField K v a) ≤ WithZero.exp (-(n : ℤ)) := by
  let : Algebra (𝓞 K) S := StructureSheaf.stalkAlgebra (𝓞 K) (integerPrime K v)
  have : IsLocalization.AtPrime S v.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (𝓞 K) (integerPrime K v)
  have he := Arithmetic.mem_localModulus_iff K (v.asIdeal ^ n) v
    (Localization.mapToFractionRing K v.asIdeal.primeCompl S
      v.asIdeal.primeCompl_le_nonZeroDivisors) (pow_ne_zero n v.prime.ne_zero) a
  rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal,
    multiplicity_pow_self_of_prime v.prime] at he
  exact he

/-- The canonical map from the arithmetic stalk to the completed integers. -/
def integerStalkToCompletion : S →+* R :=
  ((algebraMap K E).comp (integerStalkToField K v)).codRestrict (R).toSubring fun a => by
    change Valued.v (integerStalkToField K v a : E) ≤ 1
    rw [v.valuedAdicCompletion_eq_valuation']
    have he := mem_integerStalk_pow_iff K v 0 a
    rw [pow_zero, Ideal.one_eq_top, Nat.cast_zero, neg_zero, WithZero.exp_zero] at he
    exact he.mp (Submodule.mem_top)

/-- Completion and passage to the fraction field commute. -/
theorem integerStalkToCompletion_comp :
    (algebraMap R E).comp (integerStalkToCompletion K v) =
      (algebraMap K E).comp (integerStalkToField K v) := rfl

/-- Completion preserves and reflects every stage of the maximal-ideal filtration. -/
theorem integerStalkToCompletion_mem_pow_iff (n : ℕ) (a : S) :
    integerStalkToCompletion K v a ∈ maximalIdeal R ^ n ↔ a ∈ maximalIdeal S ^ n := by
  change integerStalkToCompletion K v a ∈ v.completionIdeal K ^ n ↔ _
  rw [HeightOneSpectrum.adicCompletion.mem_completionIdeal_pow, mem_integerStalk_pow_iff]
  exact (congrArg (· ≤ WithZero.exp (-(n : ℤ)))
    (v.valuedAdicCompletion_eq_valuation' (K := K) (integerStalkToField K v a))).to_iff

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
