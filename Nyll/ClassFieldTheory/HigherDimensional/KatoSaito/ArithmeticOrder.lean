/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ArithmeticPointDivisor
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.DivisorInterior
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModelGeometry
public import Nyll.SchemeTheory.Cycles.Zero.DedekindOrder

/-! # The order of an arithmetic divisor in generic-field coordinates -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich IsDedekindDomain
open HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.KatoSaito

variable (K : Type u) [Field K] [NumberField K]

local notation "X" => Spec (CommRingCat.of (𝓞 K))

open TopologicalSpace EtaleFundamentalGroups Stacks.Chow
open scoped nonZeroDivisors

theorem integer_height : Order.height (genericPoint X) = 1 := by
  have h := Wiesend.Mixed.CurveModel.dimension_numberRing_open K (𝟙 (X))
  rw [topologicalKrullDim_eq_height_generic] at h
  exact WithBot.coe_injective h

/-- The isomorphism obtained from the generic stalk of the fraction-field
point is the one obtained by localization of the ring of integers. -/
theorem genericFieldSourceRingEquiv_fraction (S : CommRingCat.{u}) [IsDomain S] {L : Type u}
    [Field L] [Algebra S L] [IsFractionRing S L]
    [IsDominant (Spec.map (CommRingCat.ofHom (algebraMap S L)))] :
    let η := Spec.map (CommRingCat.ofHom (algebraMap S L))
    let _ : IsPreimmersion η := IsPreimmersion.of_isLocalization (nonZeroDivisors S)
    genericFieldSourceRingEquiv η = specFunctionFieldEquiv S L := by
  intro η hp
  have he := genericFieldSourceIso_hom_fromSpecStalk (η)
  rw [Spec.fromSpecStalk_eq] at he
  have hs : (genericFieldSourceRingEquiv (η)).toRingHom.comp
      (specAlgebraMap S) = algebraMap S L := by
    have h : CommRingCat.ofHom ((genericFieldSourceRingEquiv (η)).toRingHom.comp
        (specAlgebraMap S)) = CommRingCat.ofHom (algebraMap S L) := by
      apply Spec.map_injective
      change Spec.map (CommRingCat.ofHom (specAlgebraMap S) ≫
        CommRingCat.ofHom (genericFieldSourceRingEquiv (η)).toRingHom) = _
      rw [Spec.map_comp]
      exact he
    exact congrArg CommRingCat.Hom.hom h
  apply RingEquiv.toRingHom_injective
  apply IsFractionRing.ringHom_ext (A := S)
  intro a
  exact (DFunLike.congr_fun hs a).trans
    (specFunctionFieldEquiv_specAlgebraMap S L a).symm

end HigherDimensionalClassFieldTheory.KatoSaito
