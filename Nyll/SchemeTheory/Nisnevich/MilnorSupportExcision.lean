/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRestriction
public import Nyll.SchemeTheory.Nisnevich.Excision

/-! # Excision of the complement of the generic point in a DVR

Restriction from a DVR to a local étale chart preserving the residue
field is an isomorphism on cohomology supported at the closed point.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite RingMilnor CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (p : Spec (.of R) ⟶ X) [Etale p] (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]

/-- The structural map of the punctured spectrum as a test object. -/
abbrev atFraction := Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ p

instance etale_atFraction : Etale (atFraction p F) := by
  have := isOpenImmersion_SpecMap_fractionField_of_dvr R F
  unfold atFraction
  infer_instance

/-- Inclusion of the punctured spectrum as a map in the test site. -/
def puncture : Etale.mk (atFraction p F) ⟶ Etale.mk p :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R F))) rfl

instance isOpenImmersion_puncture : IsOpenImmersion (puncture p F).left :=
  isOpenImmersion_SpecMap_fractionField_of_dvr R F

instance mono_puncture : Mono (puncture p F) := mono_of_open _

namespace Chart

variable (C : Chart R)

theorem spec_fractionMap_comp :
    Spec.map (CommRingCat.ofHom (C.fractionMap F)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R F)) =
    Spec.map (CommRingCat.ofHom (algebraMap C.S (FractionRing C.S))) ≫
      Spec.map (CommRingCat.ofHom C.f) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (ConcreteCategory.hom_ext _ _ (C.fractionMap_apply F))

/-- Restriction of a pointed chart to the generic points. -/
def fractionOver :
    Etale.mk (atFraction (C.structureMap p) (FractionRing C.S)) ⟶ Etale.mk (atFraction p F) :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (C.fractionMap F))) (by
    change Spec.map (CommRingCat.ofHom (C.fractionMap F)) ≫ atFraction p F =
      atFraction (C.structureMap p) (FractionRing C.S)
    unfold atFraction structureMap
    rw [← Category.assoc, C.spec_fractionMap_comp F, Category.assoc])

theorem fractionOver_puncture :
    C.fractionOver p F ≫ puncture p F =
      puncture (C.structureMap p) (FractionRing C.S) ≫ C.over p :=
  MorphismProperty.Over.Hom.ext (C.spec_fractionMap_comp F)

/-- Pullback to a pointed chart identifies cohomology with supports in every degree. -/
theorem supportMap_bijective
    (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    Function.Bijective (supportMap G (puncture (C.structureMap p) (FractionRing C.S))
      (puncture p F) (C.fractionOver p F) (C.over p) (C.fractionOver_puncture p F) n) :=
  supportMap_bijective_of_excision _ _ _ _ _ (C.preimage_puncture F) (C.uniqueFieldLifts F) G n

end Chart

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
