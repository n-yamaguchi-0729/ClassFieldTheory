/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.AmbientPrimeComparison
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.IntrinsicFrobeniusFixedField

/-!
# Intrinsic fixed-field prime comparison

This module compares intrinsic local Artin maps with the ambient fixed-field norm-residue symbol.
-/

@[expose] public section

noncomputable section

namespace LocalClassFieldTheory

universe u

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open scoped ValuativeRel

section IntrinsicFixedFieldPrimeComparison

variable
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : FiniteAbstractField
      Gal(SeparableClosure K/K))
    (J : ClosedSubgroup Gal(SeparableClosure K/K))
    (hJH : J.toSubgroup ≤ H.field.toSubgroup)
    [hJnormal : (extensionSubgroup H.field J hJH).Normal]
    [hJfinite : Finite
      (H.field.toSubgroup ⧸ extensionSubgroup H.field J hJH)]
    (e : intrinsicFixedFieldSeparableClosureEquiv K H)

local notation "F" =>
  abstractFixedField K (SeparableClosure K) H.field

local notation "E" =>
  abstractRelativeFixedField K (SeparableClosure K) hJH

local notation "iFE" =>
  e.symm.toAlgHom.comp
    (IntermediateField.val
      (abstractRelativeFixedField
        K (SeparableClosure K) hJH))

local notation "EI" =>
  finiteGaloisAbstractExtensionOfEmbedding F E iFE

local notation "RF" =>
  FiniteAbstractField.toFiniteResidueAbstractField
    (intrinsicFiniteAbstractBase F)
    (localResidueDatum F)

local notation "RH" =>
  FiniteAbstractField.toFiniteResidueAbstractField
    H (localResidueDatum K)

local notation "qF" =>
  finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding F E iFE

local notation "qH" =>
  abstractExtensionQuotientEquivGaloisGroup
    K (SeparableClosure K) H.field J hJH hJnormal

attribute [local instance] finiteFixedFieldSeparableClosureAlgebra
  finiteFixedFieldSeparableClosureSMul FiniteAbstractField.finite
attribute [local instance] finiteFixedFieldFiniteDimensional finiteFixedFieldNormedField
  finiteFixedFieldValuativeRel finiteFixedFieldLocalField

local instance intrinsicPrimeComparison_extensionFiniteDimensional :
    FiniteDimensional F E :=
  abstractRelativeFixedField_finiteDimensional
    K (SeparableClosure K) H.field J hJH H.finite hJfinite

local instance intrinsicPrimeComparison_extensionGalois :
    IsGalois F E :=
  abstractRelativeFixedField_isGalois
    K (SeparableClosure K) H.field J hJH hJnormal

local instance intrinsicPrimeComparison_extensionNormal :
    (extensionSubgroup
      (intrinsicAbstractBase F) (EI).field (EI).below).Normal :=
  (EI).normal

local instance intrinsicPrimeComparison_extensionFinite :
    Finite
      ((intrinsicAbstractBase F).toSubgroup ⧸
        extensionSubgroup
          (intrinsicAbstractBase F) (EI).field (EI).below) :=
  (EI).finite

local instance intrinsicPrimeComparison_residueExtensionFinite :
    Finite
      ((RF).field.toSubgroup ⧸
        extensionSubgroup (RF).field (EI).field (EI).below) := by
  change Finite
    ((intrinsicAbstractBase F).toSubgroup ⧸
      extensionSubgroup
        (intrinsicAbstractBase F) (EI).field (EI).below)
  exact intrinsicPrimeComparison_extensionFinite K H J hJH e

/-- The local Artin homomorphism of the actual finite fixed-field extension,
using the canonical local structure constructed from the original field. -/
noncomputable def intrinsicFixedFieldLocalArtinMonoidHom :
    Additive Fˣ →+ Additive (Group.Abelianization Gal(E/F)) :=
  MonoidHom.toAdditive (localArtinMonoidHom F E)

/-- The concrete norm-residue symbol of the intrinsic finite extension,
evaluated at a unit of the finite fixed field. -/
noncomputable def intrinsicFixedFieldConcreteSymbolValue
    (x : Fˣ) : Group.Abelianization Gal(E/F) :=
  concreteNormResidueSymbolOfEmbedding
    F E iFE
    (localResidueDatum F)
    (localHenselianValuation F)
    (separableClosureUnits_isClassFormation F) x

private def intrinsicFixedFieldConcretePrimeComparison
    (x : Fˣ) (z : Group.Abelianization Gal(E/F)) : Prop :=
  intrinsicFixedFieldConcreteSymbolValue K H J hJH e x =
    z

private def intrinsicFixedFieldAmbientPrimeComparison
    (_e : intrinsicFixedFieldSeparableClosureEquiv K H)
    (x : Fˣ) (z : Group.Abelianization Gal(E/F)) : Prop :=
  abstractFixedFieldNormResidueSymbol
      K (SeparableClosure K)
      (localResidueDatum K)
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K)
      H.field J hJH (Additive.ofMul x) =
    Additive.ofMul z

/-- Map an intrinsic extension-quotient class to the abelianization of the
intrinsic finite-extension Galois group. -/
def intrinsicFixedFieldSourceFrobeniusAbelianization
    (q : (EI).extensionQuotient) :
    Group.Abelianization Gal(E/F) :=
  Group.Abelianization.of (qF q)

/-- Restrict a transported ambient Frobenius element and map the resulting
class to the abelianization of the intrinsic finite-extension Galois group. -/
def intrinsicFixedFieldAmbientFrobeniusAbelianization
    (σ :
      (localResidueDatum F).FrobeniusElements
        RF (EI).field (EI).below) :
    Group.Abelianization Gal(E/F) :=
  (qH).abelianizationCongr
    (Group.Abelianization.of
      ((localResidueDatum K).frobeniusRestriction
        RH J hJH
        (intrinsicFrobeniusElementToAmbientFixedField
          K H J hJH e σ)))

/-- The intrinsic closed subgroup fixed by the Frobenius element associated to
the finite fixed-field extension. -/
abbrev intrinsicFixedFieldFrobeniusSourceClosedField
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :=
  (localResidueDatum F).frobeniusFixedField
    RF (EI).field (EI).below σ

/-- The intrinsic Frobenius-fixed closed subgroup lies below the intrinsic
absolute-base subgroup. -/
theorem intrinsicFixedFieldFrobeniusSourceBelow
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    (intrinsicFixedFieldFrobeniusSourceClosedField
        K H J hJH e σ).toSubgroup ≤
      (intrinsicAbstractBase F).toSubgroup :=
  (localResidueDatum F).frobeniusFixedField_le
    RF (EI).field (EI).below σ

/-- The intrinsic abstract fixed field cut out by the intrinsic
Frobenius-fixed closed subgroup. -/
abbrev intrinsicFixedFieldFrobeniusSourceField
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :=
  abstractFixedField F (SeparableClosure F)
    (intrinsicFixedFieldFrobeniusSourceClosedField
      K H J hJH e σ)

/-- The ambient Frobenius-fixed closed subgroup obtained after transporting
the intrinsic Frobenius element. -/
abbrev intrinsicFixedFieldFrobeniusAmbientClosedField
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :=
  (localResidueDatum K).frobeniusFixedField
    RH J hJH
    (intrinsicFrobeniusElementToAmbientFixedField
      K H J hJH e σ)

/-- The transported ambient Frobenius-fixed subgroup lies below the ambient
finite fixed subgroup. -/
theorem intrinsicFixedFieldFrobeniusAmbientBelow
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    (intrinsicFixedFieldFrobeniusAmbientClosedField
        K H J hJH e σ).toSubgroup ≤ H.field.toSubgroup :=
  (localResidueDatum K).frobeniusFixedField_le
    RH J hJH
    (intrinsicFrobeniusElementToAmbientFixedField
      K H J hJH e σ)

/-- The ambient relative fixed field cut out by the transported
Frobenius-fixed subgroup. -/
abbrev intrinsicFixedFieldFrobeniusAmbientField
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :=
  abstractRelativeFixedField K (SeparableClosure K)
    (intrinsicFixedFieldFrobeniusAmbientBelow
      K H J hJH e σ)

local instance intrinsicPrimeComparison_frobeniusSourceAlgebra
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    Algebra F
      (intrinsicFixedFieldFrobeniusSourceField
        K H J hJH e σ) :=
  (intrinsicFixedFieldFrobeniusSourceField
    K H J hJH e σ).algebra

local instance intrinsicPrimeComparison_frobeniusSourceFiniteDimensional
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    @FiniteDimensional F
      (intrinsicFixedFieldFrobeniusSourceField
        K H J hJH e σ)
      _ _
      (@Algebra.toModule F
        (intrinsicFixedFieldFrobeniusSourceField
          K H J hJH e σ)
        _ _
        (intrinsicPrimeComparison_frobeniusSourceAlgebra
          K H J hJH e σ)) := by
  let : Algebra F
      (intrinsicFixedFieldFrobeniusSourceField
        K H J hJH e σ) :=
    intrinsicPrimeComparison_frobeniusSourceAlgebra
      K H J hJH e σ
  let _hRFFinite :
      Finite
        ((RF).field.toSubgroup ⧸
          extensionSubgroup (RF).field (EI).field (EI).below) :=
    intrinsicPrimeComparison_residueExtensionFinite
      K H J hJH e
  exact
    @abstractFixedField_finiteDimensional
      F (SeparableClosure F) _ _ inferInstance inferInstance
      (intrinsicFixedFieldFrobeniusSourceClosedField
        K H J hJH e σ)
      ((localResidueDatum F).frobeniusFixedField_absoluteFinite
        (intrinsicFiniteAbstractBase F) (EI).field (EI).below σ)

local instance intrinsicPrimeComparison_frobeniusSourceNormed
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    NontriviallyNormedField
      (intrinsicFixedFieldFrobeniusSourceField
        K H J hJH e σ) :=
  finiteExtensionSpectralNormedField F
    (intrinsicFixedFieldFrobeniusSourceField
      K H J hJH e σ)

local instance intrinsicPrimeComparison_frobeniusSourceValuative
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    ValuativeRel
      (intrinsicFixedFieldFrobeniusSourceField
        K H J hJH e σ) :=
  finiteExtensionSpectralValuativeRel F
    (intrinsicFixedFieldFrobeniusSourceField
      K H J hJH e σ)

local instance intrinsicPrimeComparison_frobeniusSourceLocal
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    IsNonarchimedeanLocalField
      (intrinsicFixedFieldFrobeniusSourceField
        K H J hJH e σ) :=
  finiteExtensionSpectralIsNonarchimedeanLocalField F
    (intrinsicFixedFieldFrobeniusSourceField
      K H J hJH e σ)

local instance intrinsicPrimeComparison_frobeniusSourceValuationExtension
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    Valuation.HasExtension
      (ValuativeRel.valuation F)
      (ValuativeRel.valuation
        (intrinsicFixedFieldFrobeniusSourceField
          K H J hJH e σ)) :=
  finiteExtensionSpectralValuation_hasExtension F
    (intrinsicFixedFieldFrobeniusSourceField
      K H J hJH e σ)

local instance intrinsicPrimeComparison_frobeniusAmbientAlgebraK
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    Algebra K
      (intrinsicFixedFieldFrobeniusAmbientField
        K H J hJH e σ) :=
  (abstractFixedField K (SeparableClosure K)
    (intrinsicFixedFieldFrobeniusAmbientClosedField
      K H J hJH e σ)).algebra

local instance intrinsicPrimeComparison_frobeniusAmbientAlgebraF
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    Algebra F
      (intrinsicFixedFieldFrobeniusAmbientField
        K H J hJH e σ) :=
  (intrinsicFixedFieldFrobeniusAmbientField
    K H J hJH e σ).algebra

local instance intrinsicPrimeComparison_frobeniusAmbientFiniteDimensionalK
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    @FiniteDimensional K
      (intrinsicFixedFieldFrobeniusAmbientField
        K H J hJH e σ)
      _ _
      (@Algebra.toModule K
        (intrinsicFixedFieldFrobeniusAmbientField
          K H J hJH e σ)
        _ _
        (intrinsicPrimeComparison_frobeniusAmbientAlgebraK
          K H J hJH e σ)) := by
  let : Algebra K
      (intrinsicFixedFieldFrobeniusAmbientField
        K H J hJH e σ) :=
    intrinsicPrimeComparison_frobeniusAmbientAlgebraK
      K H J hJH e σ
  change FiniteDimensional K
    (abstractFixedField K (SeparableClosure K)
      (intrinsicFixedFieldFrobeniusAmbientClosedField
        K H J hJH e σ))
  exact
    abstractFixedField_finiteDimensional
      K (SeparableClosure K)
      (intrinsicFixedFieldFrobeniusAmbientClosedField
        K H J hJH e σ)
      ((localResidueDatum K).frobeniusFixedField_absoluteFinite
        H J hJH
        (intrinsicFrobeniusElementToAmbientFixedField
          K H J hJH e σ))

local instance intrinsicPrimeComparison_frobeniusAmbientNormed
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    NontriviallyNormedField
      (intrinsicFixedFieldFrobeniusAmbientField
        K H J hJH e σ) :=
  finiteExtensionSpectralNormedField K
    (intrinsicFixedFieldFrobeniusAmbientField
      K H J hJH e σ)

local instance intrinsicPrimeComparison_frobeniusAmbientValuative
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    ValuativeRel
      (intrinsicFixedFieldFrobeniusAmbientField
        K H J hJH e σ) :=
  finiteExtensionSpectralValuativeRel K
    (intrinsicFixedFieldFrobeniusAmbientField
      K H J hJH e σ)

local instance intrinsicPrimeComparison_frobeniusAmbientLocal
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    IsNonarchimedeanLocalField
      (intrinsicFixedFieldFrobeniusAmbientField
        K H J hJH e σ) :=
  finiteExtensionSpectralIsNonarchimedeanLocalField K
    (intrinsicFixedFieldFrobeniusAmbientField
      K H J hJH e σ)

local instance intrinsicPrimeComparison_frobeniusAmbientValuationExtension
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    Valuation.HasExtension
      (ValuativeRel.valuation K)
      (ValuativeRel.valuation
        (intrinsicFixedFieldFrobeniusAmbientField
          K H J hJH e σ)) :=
  finiteExtensionSpectralValuation_hasExtension K
    (intrinsicFixedFieldFrobeniusAmbientField
      K H J hJH e σ)

local instance intrinsicPrimeComparison_frobeniusAmbientFiniteDimensionalF
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    @FiniteDimensional F
      (intrinsicFixedFieldFrobeniusAmbientField
        K H J hJH e σ)
      _ _
      (@Algebra.toModule F
        (intrinsicFixedFieldFrobeniusAmbientField
          K H J hJH e σ)
        _ _
        (intrinsicPrimeComparison_frobeniusAmbientAlgebraF
          K H J hJH e σ)) := by
  let : Algebra F
      (intrinsicFixedFieldFrobeniusAmbientField
        K H J hJH e σ) :=
    intrinsicPrimeComparison_frobeniusAmbientAlgebraF
      K H J hJH e σ
  exact
    abstractRelativeFixedField_finiteDimensional
      K (SeparableClosure K) H.field
      (intrinsicFixedFieldFrobeniusAmbientClosedField
        K H J hJH e σ)
      (intrinsicFixedFieldFrobeniusAmbientBelow
        K H J hJH e σ)
      H.finite
      ((localResidueDatum K).frobeniusFixedField_finite
        RH J hJH
        (intrinsicFrobeniusElementToAmbientFixedField
          K H J hJH e σ))

/-- The canonical algebra embedding of the ambient Frobenius fixed field into
the ambient separable closure. -/
def intrinsicFixedFieldFrobeniusAmbientEmbedding
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    intrinsicFixedFieldFrobeniusAmbientField
        K H J hJH e σ →ₐ[K]
      SeparableClosure K :=
  (abstractFixedField K (SeparableClosure K)
    (intrinsicFixedFieldFrobeniusAmbientClosedField
      K H J hJH e σ)).val

local instance intrinsicPrimeComparison_frobeniusAmbientSeparable
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    Algebra.IsSeparable K
      (intrinsicFixedFieldFrobeniusAmbientField
        K H J hJH e σ) :=
  by
    change Algebra.IsSeparable K
      (abstractFixedField K (SeparableClosure K)
        (intrinsicFixedFieldFrobeniusAmbientClosedField
          K H J hJH e σ))
    infer_instance

/-- The canonical algebra equivalence from the intrinsic Frobenius fixed field
to the corresponding ambient Frobenius fixed field. -/
noncomputable def intrinsicFixedFieldFrobeniusAlgEquiv
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    @AlgEquiv F (intrinsicFixedFieldFrobeniusSourceField K H J hJH e σ)
      (intrinsicFixedFieldFrobeniusAmbientField K H J hJH e σ) _ _ _ _
      (intrinsicPrimeComparison_frobeniusSourceAlgebra K H J hJH e σ).toSMul
      (intrinsicPrimeComparison_frobeniusAmbientAlgebraF K H J hJH e σ).toSMul :=
  intrinsicFrobeniusFixedFieldEquivAmbientFixedField
    K H J hJH e σ

/-- The underlying ring equivalence of the canonical equivalence between the
intrinsic and ambient Frobenius fixed fields. -/
noncomputable def intrinsicFixedFieldFrobeniusRingEquiv
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    intrinsicFixedFieldFrobeniusSourceField
        K H J hJH e σ ≃+*
      intrinsicFixedFieldFrobeniusAmbientField
        K H J hJH e σ :=
  @AlgEquiv.toRingEquiv F
    (intrinsicFixedFieldFrobeniusSourceField K H J hJH e σ)
    (intrinsicFixedFieldFrobeniusAmbientField K H J hJH e σ) _ _ _ _
    (intrinsicPrimeComparison_frobeniusSourceAlgebra K H J hJH e σ).toSMul
    (intrinsicPrimeComparison_frobeniusAmbientAlgebraF K H J hJH e σ).toSMul
    (intrinsicFixedFieldFrobeniusAlgEquiv K H J hJH e σ)

/-- The canonical intrinsic-to-ambient Frobenius fixed-field equivalence
identifies their valuation subrings. -/
theorem intrinsicFixedFieldFrobenius_valuationSubring_mem
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e)
    (x :
      intrinsicFixedFieldFrobeniusSourceField
        K H J hJH e σ) :
    x ∈
        (ValuativeRel.valuation
          (intrinsicFixedFieldFrobeniusSourceField
            K H J hJH e σ)).valuationSubring ↔
      intrinsicFixedFieldFrobeniusRingEquiv
          K H J hJH e σ x ∈
        (ValuativeRel.valuation
          (intrinsicFixedFieldFrobeniusAmbientField
            K H J hJH e σ)).valuationSubring := by
  exact
    valuationSubring_mem_iff_of_separableClosureRingEquiv
      F K
      (intrinsicFixedFieldFrobeniusSourceField
        K H J hJH e σ)
      (intrinsicFixedFieldFrobeniusAmbientField
        K H J hJH e σ)
      (intrinsicFixedFieldFrobeniusSourceField
        K H J hJH e σ).val
      (intrinsicFixedFieldFrobeniusAmbientEmbedding
        K H J hJH e σ)
      e.toRingEquiv
      (localSeparableValuationSubring_eq_comap_abstractFixedFieldEquiv
        K H e)
      (intrinsicFixedFieldFrobeniusRingEquiv
        K H J hJH e σ)
      (intrinsicFrobeniusFixedFieldEquivAmbientFixedField_apply_val
        K H J hJH e σ)
      x

private noncomputable def intrinsicFixedFieldFrobeniusSourcePrimeUnit
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    (intrinsicFixedFieldFrobeniusSourceField
      K H J hJH e σ)ˣ :=
  Classical.choose
    (exists_valuationOne_unit_of_ringEquiv
      (intrinsicFixedFieldFrobeniusSourceField
        K H J hJH e σ)
      (intrinsicFixedFieldFrobeniusAmbientField
        K H J hJH e σ)
      (intrinsicFixedFieldFrobeniusRingEquiv
        K H J hJH e σ)
      (intrinsicFixedFieldFrobenius_valuationSubring_mem
        K H J hJH e σ))

private theorem intrinsicFixedFieldFrobeniusSourcePrimeUnit_valuation
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    IsNonarchimedeanLocalField.valuationMap
        (intrinsicFixedFieldFrobeniusSourceField
          K H J hJH e σ)
        (Additive.ofMul
          (intrinsicFixedFieldFrobeniusSourcePrimeUnit
            K H J hJH e σ)) =
      1 :=
  (Classical.choose_spec
    (exists_valuationOne_unit_of_ringEquiv
      (intrinsicFixedFieldFrobeniusSourceField
        K H J hJH e σ)
      (intrinsicFixedFieldFrobeniusAmbientField
        K H J hJH e σ)
      (intrinsicFixedFieldFrobeniusRingEquiv
        K H J hJH e σ)
      (intrinsicFixedFieldFrobenius_valuationSubring_mem
        K H J hJH e σ))).1

private noncomputable def intrinsicFixedFieldFrobeniusAmbientPrimeUnit
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    (intrinsicFixedFieldFrobeniusAmbientField
      K H J hJH e σ)ˣ :=
  Units.mapEquiv
    (intrinsicFixedFieldFrobeniusRingEquiv
      K H J hJH e σ).toMulEquiv
    (intrinsicFixedFieldFrobeniusSourcePrimeUnit
      K H J hJH e σ)

private theorem intrinsicFixedFieldFrobeniusAmbientPrimeUnit_valuation
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    IsNonarchimedeanLocalField.valuationMap
        (intrinsicFixedFieldFrobeniusAmbientField
          K H J hJH e σ)
        (Additive.ofMul
          (intrinsicFixedFieldFrobeniusAmbientPrimeUnit
            K H J hJH e σ)) =
      1 :=
  (Classical.choose_spec
    (exists_valuationOne_unit_of_ringEquiv
      (intrinsicFixedFieldFrobeniusSourceField
        K H J hJH e σ)
      (intrinsicFixedFieldFrobeniusAmbientField
        K H J hJH e σ)
      (intrinsicFixedFieldFrobeniusRingEquiv
        K H J hJH e σ)
      (intrinsicFixedFieldFrobenius_valuationSubring_mem
        K H J hJH e σ))).2

private noncomputable def intrinsicFixedFieldFrobeniusPrimeNorm
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) : Fˣ :=
  normUnits F
    (intrinsicFixedFieldFrobeniusSourceField
      K H J hJH e σ)
    (intrinsicFixedFieldFrobeniusSourcePrimeUnit
      K H J hJH e σ)

local instance intrinsicPrimeComparison_frobeniusSourceQuotientFinite
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    Finite
      ((intrinsicAbstractBase F).toSubgroup ⧸
        extensionSubgroup
          (intrinsicAbstractBase F)
          (intrinsicFixedFieldFrobeniusSourceClosedField
            K H J hJH e σ)
          (intrinsicFixedFieldFrobeniusSourceBelow
            K H J hJH e σ)) := by
  change Finite
    ((RF).field.toSubgroup ⧸
      extensionSubgroup
        (RF).field
        (intrinsicFixedFieldFrobeniusSourceClosedField
          K H J hJH e σ)
        (intrinsicFixedFieldFrobeniusSourceBelow
          K H J hJH e σ))
  exact
    (localResidueDatum F).frobeniusFixedField_finite
      RF (EI).field (EI).below σ

/-- Package the intrinsic Frobenius-fixed subgroup as a finite abstract field
inside the intrinsic absolute Galois group. -/
def intrinsicFixedFieldFrobeniusSourceAbstractField
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    FiniteAbstractField Gal(SeparableClosure F/F) := by
  letI _hExtensionFinite :
      Finite
        ((intrinsicAbstractBase F).toSubgroup ⧸
          extensionSubgroup
            (intrinsicAbstractBase F) (EI).field (EI).below) :=
    intrinsicPrimeComparison_extensionFinite
      K H J hJH e
  letI _hResidueExtensionFinite :
      Finite
        ((RF).field.toSubgroup ⧸
          extensionSubgroup (RF).field (EI).field (EI).below) :=
    intrinsicPrimeComparison_residueExtensionFinite
      K H J hJH e
  exact
    ⟨intrinsicFixedFieldFrobeniusSourceClosedField
        K H J hJH e σ,
      (localResidueDatum F).frobeniusFixedField_absoluteFinite
        (intrinsicFiniteAbstractBase F) (EI).field (EI).below σ⟩

private noncomputable def intrinsicFixedFieldFrobeniusSourcePrimeElement
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    ambientFixedAddSubgroup
      (intrinsicAbsoluteUnits F)
      (intrinsicFixedFieldFrobeniusSourceClosedField
        K H J hJH e σ) :=
  abstractFixedFieldUnitsEquivGaloisFixed
    F (SeparableClosure F)
    (intrinsicFixedFieldFrobeniusSourceClosedField
      K H J hJH e σ)
    (Additive.ofMul
      (intrinsicFixedFieldFrobeniusSourcePrimeUnit
        K H J hJH e σ))

private theorem intrinsicFixedFieldFrobeniusSourcePrimeElement_isPrime
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    (localHenselianValuation F).IsPrimeElement
      (intrinsicFixedFieldFrobeniusSourceAbstractField
        K H J hJH e σ)
      (intrinsicFixedFieldFrobeniusSourcePrimeElement
        K H J hJH e σ) :=
  localHenselianValuation_isPrimeElement_abstractFixedField
    F
    (intrinsicFixedFieldFrobeniusSourceAbstractField
      K H J hJH e σ)
    (intrinsicFixedFieldFrobeniusSourcePrimeUnit
      K H J hJH e σ)
    (intrinsicFixedFieldFrobeniusSourcePrimeUnit_valuation
      K H J hJH e σ)

private theorem intrinsicFixedFieldFrobeniusPrimeNorm_relativeNorm
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    relativeNorm
        (intrinsicAbsoluteUnits F)
        (intrinsicAbstractBase F)
        (intrinsicFixedFieldFrobeniusSourceClosedField
          K H J hJH e σ)
        (intrinsicFixedFieldFrobeniusSourceBelow
          K H J hJH e σ)
        (intrinsicFixedFieldFrobeniusSourcePrimeElement
          K H J hJH e σ) =
      baseUnitsEquivGaloisAmbientFixed F (SeparableClosure F)
        (Additive.ofMul
          (intrinsicFixedFieldFrobeniusPrimeNorm
            K H J hJH e σ)) :=
  relativeNorm_intrinsicAbstractBase_abstractFixedFieldUnit
    F
    (intrinsicFixedFieldFrobeniusSourceClosedField
      K H J hJH e σ)
    (intrinsicFixedFieldFrobeniusSourceBelow
      K H J hJH e σ)
    (intrinsicFixedFieldFrobeniusSourcePrimeUnit
      K H J hJH e σ)

/-- Package the transported ambient Frobenius-fixed subgroup as a finite
abstract field inside the ambient absolute Galois group. -/
def intrinsicFixedFieldFrobeniusAmbientAbstractField
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    FiniteAbstractField Gal(SeparableClosure K/K) :=
  ⟨intrinsicFixedFieldFrobeniusAmbientClosedField
      K H J hJH e σ,
    (localResidueDatum K).frobeniusFixedField_absoluteFinite
      H J hJH
      (intrinsicFrobeniusElementToAmbientFixedField
        K H J hJH e σ)⟩

private noncomputable def intrinsicFixedFieldFrobeniusAmbientPrimeElement
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    ambientFixedAddSubgroup
      (galoisAmbientUnitsRep K (SeparableClosure K))
      (intrinsicFixedFieldFrobeniusAmbientClosedField
        K H J hJH e σ) :=
  abstractRelativeFixedFieldUnitsEquivGaloisFixed
    K (SeparableClosure K) H.field
    (intrinsicFixedFieldFrobeniusAmbientClosedField
      K H J hJH e σ)
    (intrinsicFixedFieldFrobeniusAmbientBelow
      K H J hJH e σ)
    (Additive.ofMul
      (intrinsicFixedFieldFrobeniusAmbientPrimeUnit
        K H J hJH e σ))

private theorem intrinsicFixedFieldFrobeniusAmbientPrimeElement_isPrime
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    (localHenselianValuation K).IsPrimeElement
      (intrinsicFixedFieldFrobeniusAmbientAbstractField
        K H J hJH e σ)
      (intrinsicFixedFieldFrobeniusAmbientPrimeElement
        K H J hJH e σ) :=
  localHenselianValuation_isPrimeElement_abstractFixedField
    K
    (intrinsicFixedFieldFrobeniusAmbientAbstractField
      K H J hJH e σ)
    (intrinsicFixedFieldFrobeniusAmbientPrimeUnit
      K H J hJH e σ)
    (intrinsicFixedFieldFrobeniusAmbientPrimeUnit_valuation
      K H J hJH e σ)

private theorem intrinsicFixedFieldFrobeniusPrimeNorm_concrete
    (q : (EI).extensionQuotient)
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e)
    (hσ :
      (localResidueDatum F).frobeniusRestriction
        RF (EI).field (EI).below σ = q) :
    intrinsicFixedFieldConcretePrimeComparison
      K H J hJH e
      (intrinsicFixedFieldFrobeniusPrimeNorm
        K H J hJH e σ)
      (intrinsicFixedFieldSourceFrobeniusAbelianization
        K H J hJH e q) := by
  unfold intrinsicFixedFieldConcretePrimeComparison
  unfold intrinsicFixedFieldSourceFrobeniusAbelianization
  unfold intrinsicFixedFieldConcreteSymbolValue
  exact
    concreteNormResidueSymbolOfEmbedding_apply_primeNorm
      F E iFE
      (localResidueDatum F)
      (localHenselianValuation F)
      (separableClosureUnits_isClassFormation F)
      q σ hσ
      (intrinsicFixedFieldFrobeniusSourcePrimeElement
        K H J hJH e σ)
      (by
        simpa only [intrinsicFixedFieldFrobeniusSourceAbstractField] using
          (intrinsicFixedFieldFrobeniusSourcePrimeElement_isPrime
            K H J hJH e σ))
      (intrinsicFixedFieldFrobeniusPrimeNorm
        K H J hJH e σ)
      (by
        simpa only [intrinsicFixedFieldFrobeniusSourceClosedField] using
          (intrinsicFixedFieldFrobeniusPrimeNorm_relativeNorm
            K H J hJH e σ).symm)

private theorem intrinsicFixedFieldFrobeniusPrimeNorm_ambient
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    intrinsicFixedFieldAmbientPrimeComparison
      K H J hJH e
      (intrinsicFixedFieldFrobeniusPrimeNorm
        K H J hJH e σ)
      (intrinsicFixedFieldAmbientFrobeniusAbelianization
        K H J hJH e σ) := by
  unfold intrinsicFixedFieldAmbientPrimeComparison
  unfold intrinsicFixedFieldAmbientFrobeniusAbelianization
  let phiF : F ≃+* F := RingEquiv.refl F
  let phi :=
    intrinsicFixedFieldFrobeniusRingEquiv
      K H J hJH e σ
  have hcomm :
      RingHom.comp
          (algebraMap F
            (intrinsicFixedFieldFrobeniusAmbientField
              K H J hJH e σ))
          phiF.toRingHom =
        RingHom.comp phi.toRingHom
          (algebraMap F
            (intrinsicFixedFieldFrobeniusSourceField
              K H J hJH e σ)) := by
    apply RingHom.ext
    intro x
    exact (AlgEquiv.commutes (R := F)
      (intrinsicFixedFieldFrobeniusAlgEquiv K H J hJH e σ) x).symm
  exact
    abstractFixedFieldNormResidueSymbol_eq_of_transportedValuationOneUnit
      K F
      (intrinsicFixedFieldFrobeniusSourceField
        K H J hJH e σ)
      H J hJH
      (intrinsicFrobeniusElementToAmbientFixedField
        K H J hJH e σ)
      (_hLHNorm :=
        intrinsicPrimeComparison_frobeniusAmbientNormed
          K H J hJH e σ)
      (_hLHVal :=
        intrinsicPrimeComparison_frobeniusAmbientValuative
          K H J hJH e σ)
      (_hLHLocal :=
        intrinsicPrimeComparison_frobeniusAmbientLocal
          K H J hJH e σ)
      (_hF₀LHFinite :=
        intrinsicPrimeComparison_frobeniusAmbientFiniteDimensionalF
          K H J hJH e σ)
      phiF phi hcomm
      (intrinsicFixedFieldFrobenius_valuationSubring_mem
        K H J hJH e σ)
      (intrinsicFixedFieldFrobeniusAmbientPrimeElement_isPrime
        K H J hJH e σ)


private theorem intrinsicFixedFieldFrobeniusRestriction_eq
    (σ : intrinsicFixedFieldFrobeniusElements K H J hJH e) :
    qH ((localResidueDatum K).frobeniusRestriction RH J hJH
        (intrinsicFrobeniusElementToAmbientFixedField K H J hJH e σ)) =
      qF ((localResidueDatum F).frobeniusRestriction RF (EI).field (EI).below σ) := by
  suffices h : ∀ q : intrinsicFixedFieldFrobeniusQuotient K H J hJH e,
      qH ((localResidueDatum K).extensionRestriction H.field J hJH
        (intrinsicFrobeniusQuotientEquivAmbientFixedField K H J hJH e q)) =
      qF ((localResidueDatum F).extensionRestriction
        (intrinsicAbstractBase F) (EI).field (EI).below q) from h σ.val
  intro q
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
  exact fixedFieldQuotientEquiv_mk_compatibility K H J hJH e τ

/-- Every abelianized Galois element of the intrinsic finite fixed-field
extension is represented by a unit with both its concrete norm-residue value
and its actual ambient fixed-field norm-residue value. -/
theorem exists_intrinsicFixedFieldPrimeComparison
    (z : Group.Abelianization Gal(E/F)) :
    ∃ x : Fˣ,
      concreteNormResidueSymbolOfEmbedding
          F E iFE
          (localResidueDatum F)
          (localHenselianValuation F)
          (separableClosureUnits_isClassFormation F) x = z ∧
        abstractFixedFieldNormResidueSymbol
          K (SeparableClosure K)
          (localResidueDatum K)
          (localHenselianValuation K)
          (separableClosureUnits_isClassFormation K)
          H.field J hJH (Additive.ofMul x) =
          Additive.ofMul z := by
  obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective ((qF).abelianizationCongr.symm z)
  obtain ⟨σ, hσ⟩ := (localResidueDatum F).frobeniusRestriction_surjective
    RF (EI).field (EI).below q
  have hqz : Group.Abelianization.of (qF q) = z :=
    (Group.abelianizationCongr_of qF q).symm.trans
      ((congrArg (qF).abelianizationCongr hq).trans
        ((qF).abelianizationCongr.apply_symm_apply z))
  refine ⟨intrinsicFixedFieldFrobeniusPrimeNorm K H J hJH e σ, ?_, ?_⟩
  · have hc := intrinsicFixedFieldFrobeniusPrimeNorm_concrete K H J hJH e q σ hσ
    unfold intrinsicFixedFieldConcretePrimeComparison
      intrinsicFixedFieldSourceFrobeniusAbelianization at hc
    exact hc.trans hqz
  · have ha := intrinsicFixedFieldFrobeniusPrimeNorm_ambient K H J hJH e σ
    unfold intrinsicFixedFieldAmbientPrimeComparison
      intrinsicFixedFieldAmbientFrobeniusAbelianization at ha
    have hres := (intrinsicFixedFieldFrobeniusRestriction_eq K H J hJH e σ).trans
      (congrArg qF hσ)
    refine ha.trans (congrArg Additive.ofMul ?_)
    exact (Group.abelianizationCongr_of qH _).trans
      ((congrArg Group.Abelianization.of hres).trans hqz)

include e in
/-- Every unit of the intrinsic finite fixed field has a norm-class-equivalent
representative whose ambient fixed-field norm-residue value is the actual
local Artin value of the original unit. -/
theorem exists_intrinsicFixedFieldNormClassRepresentative
    (a : Fˣ) :
    ∃ x : Fˣ,
      normClass F E a = normClass F E x ∧
        abstractFixedFieldNormResidueSymbol
          K (SeparableClosure K)
          (localResidueDatum K)
          (localHenselianValuation K)
          (separableClosureUnits_isClassFormation K)
          H.field J hJH (Additive.ofMul x) =
          intrinsicFixedFieldLocalArtinMonoidHom
            K H J hJH (Additive.ofMul a) := by
  let z : Group.Abelianization Gal(E/F) :=
    concreteNormResidueSymbolOfEmbedding
      F E iFE
      (localResidueDatum F)
      (localHenselianValuation F)
      (separableClosureUnits_isClassFormation F) a
  obtain ⟨x, hxconcrete, hxambient⟩ :=
    exists_intrinsicFixedFieldPrimeComparison K H J hJH e z
  refine ⟨x, ?_, ?_⟩
  · apply
      (concreteReciprocityEquivOfEmbedding
        F E iFE
        (localResidueDatum F)
        (localHenselianValuation F)
        (separableClosureUnits_isClassFormation F)).symm.injective
    exact hxconcrete.symm
  · exact hxambient.trans (congrArg Additive.ofMul
      (DFunLike.congr_fun (localArtinMonoidHom_eq_of_embedding F E iFE) a).symm)

end IntrinsicFixedFieldPrimeComparison

end LocalClassFieldTheory
