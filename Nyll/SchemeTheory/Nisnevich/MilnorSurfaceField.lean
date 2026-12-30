/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePoints
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportEtaleStalk
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion

/-! # The function field and the stalks of the punctured spectrum

The canonical field equivalence to the fraction field intertwines the
geometric stalk maps with the inclusions of the height-one localizations.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry.Scheme TopologicalSpace

namespace AlgebraicGeometry.RingMilnor.Surface

/-- Transport of symbols along a ring isomorphism. -/
def symbolsEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) (n : ℕ) :
    K A n ≃+ K B n :=
  ((symbolsFunctor n).mapIso e.toCommRingCatIso).addCommGroupIsoToAddEquiv

theorem symbolsEquiv_apply {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) (n : ℕ)
    (z : K A n) : symbolsEquiv e n z = RingMilnor.map e.toRingHom n z := rfl

section Domain

variable (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsIntegral (puncturedSpectrum R)]

/-- The canonical field identification induced from the open immersion. -/
def puncturedFieldEquiv : (puncturedSpectrum R).functionField ≃+* FractionRing R :=
  let j := puncturedSpectrumInclusion R
  let : Algebra R (puncturedSpectrum R).functionField :=
    j.functionFieldAlgebraOfIsOpenImmersionSpec (.of R)
  let : IsFractionRing R (puncturedSpectrum R).functionField :=
    j.functionField_isFractionRing_of_isOpenImmersionSpec (.of R)
  (FractionRing.algEquiv R (puncturedSpectrum R).functionField).symm.toRingEquiv

/-- The geometric and algebraic versions of the degree-two term. -/
def puncturedFunctionEquiv : K (puncturedSpectrum R).functionField 2 ≃+
    K (FractionRing R) 2 :=
  symbolsEquiv (puncturedFieldEquiv R) 2

end Domain

attribute [local instance] IsRegularLocalRing.isDomain

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] (hdim : ringKrullDim R = 2)
    (x : closedPoints (puncturedSpectrum R))

local notation "Y" => puncturedSpectrum R
local notation "P" => puncturedPointEquiv hdim x

/-- The stalk at the closed point is the localization at the corresponding prime. -/
def puncturedStalkEquiv : (Y).presheaf.stalk x.val ≃+* At P :=
  (asIso ((puncturedSpectrumInclusion R).stalkMap x.val)).commRingCatIsoToRingEquiv.symm.trans
    (StructureSheaf.stalkIso R (P).val).symm.toRingEquiv

variable [IsIntegral (puncturedSpectrum R)]

theorem puncturedFieldEquiv_stalk_symm (a : At P) :
    algebraMap ((Y).presheaf.stalk x.val) (Y).functionField ((puncturedStalkEquiv hdim x).symm a) =
      (puncturedFieldEquiv R).symm (algebraMap (At P) (FractionRing R) a) := by
  let j := puncturedSpectrumInclusion R
  let X := Spec (CommRingCat.of R)
  let b := X.presheaf.stalk (j x.val)
  let c := (Y).presheaf.stalk x.val
  let : Algebra R X.functionField := instAlgebraCarrierFunctionFieldSpec (.of R)
  let : Algebra R b := StructureSheaf.stalkAlgebra R (P).val
  let : Algebra R (Y).functionField := j.functionFieldAlgebraOfIsOpenImmersionSpec (.of R)
  let : IsFractionRing R (Y).functionField :=
    j.functionField_isFractionRing_of_isOpenImmersionSpec (.of R)
  let e := (puncturedStalkEquiv hdim x).symm
  let g := (puncturedFieldEquiv R).symm
  have he : (algebraMap c (Y).functionField).comp e.toRingHom =
      g.toRingHom.comp (algebraMap (At P) (FractionRing R)) := by
    apply IsLocalization.ringHom_ext (P).val.asIdeal.primeCompl
    apply RingHom.ext
    intro r
    change algebraMap c (Y).functionField (j.stalkMap x.val
      (StructureSheaf.stalkIso R (P).val (algebraMap R (At P) r))) =
      g (algebraMap (At P) (FractionRing R) (algebraMap R (At P) r))
    rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
    have hs : algebraMap b X.functionField (algebraMap R b r) =
        algebraMap R X.functionField r := ConcreteCategory.congr_hom
      (StructureSheaf.toStalk_stalkSpecializes
        ((genericPoint_spec X).specializes (Set.mem_univ (j x.val)))) r
    exact ((j.functionFieldMap_algebraMap_stalk j.denseRange_of_isOpenImmersion x.val
      (algebraMap R b r)).symm.trans (congrArg (j.denseFieldMap _) hs)).trans
        ((FractionRing.algEquiv R (Y).functionField).commutes r).symm
  exact RingHom.congr_fun he a

theorem puncturedFieldEquiv_stalk (a : (Y).presheaf.stalk x.val) :
    puncturedFieldEquiv R (algebraMap ((Y).presheaf.stalk x.val) (Y).functionField a) =
      algebraMap (At P) (FractionRing R) (puncturedStalkEquiv hdim x a) := by
  apply (puncturedFieldEquiv R).symm.injective
  rw [RingEquiv.symm_apply_apply, ← puncturedFieldEquiv_stalk_symm,
    RingEquiv.symm_apply_apply]

end AlgebraicGeometry.RingMilnor.Surface
