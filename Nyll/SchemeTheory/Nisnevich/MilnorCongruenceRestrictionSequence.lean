/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceRestrictionInterior

/-! # Localization of the short exact reduction sequence -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

open RingMilnor

variable {X : Scheme.{u}} (P : X.Etale) (I : X.IdealSheafData) (n : ℕ)

/-- The short exact reduction sequence restricts to the short exact
sequence of the schematic pullback. -/
def restrictMilnorSequenceIso :
    (milnorSequence I n).map (restrictSheaf P) ≅ milnorSequence (I.comap P.hom) n :=
  ShortComplex.isoMk
    (restrictRelativeIso P (symbolsFunctor n) I)
    (restrictAbsoluteIso P (symbolsFunctor n))
    (restrictOnClosedIso P (symbolsFunctor n) I)
    (restrictRelativeIso_ι P (symbolsFunctor n) I)
    (restrictReduce P (symbolsFunctor n) I).symm

theorem restrictMilnorSequence_shortExact :
    ((milnorSequence I n).map (restrictSheaf P)).ShortExact :=
  ShortComplex.shortExact_of_iso (restrictMilnorSequenceIso P I n).symm
    (milnorSequence_shortExact _ _)

variable {I} {J : X.IdealSheafData}

/-- Naturality on the whole short exact sequence, including the
map of closed fibres induced by a change of modulus. -/
theorem restrictMilnorSequenceIso_map (h : I ≤ J) :
    (restrictSheaf P).mapShortComplex.map (milnorSequenceMap n h) ≫
        (restrictMilnorSequenceIso P J n).hom =
      (restrictMilnorSequenceIso P I n).hom ≫
        milnorSequenceMap n (IdealSheafData.comap_mono P.hom h) := by
  refine ShortComplex.hom_ext _ _ (restrictRelativeIso_relax P (symbolsFunctor n) h) ?_
    (restrictReduceFurther P (symbolsFunctor n) h)
  change (restrictSheaf P).map (𝟙 (absolute (symbolsFunctor n) X)) ≫
    (restrictAbsoluteIso P (symbolsFunctor n)).hom =
      (restrictAbsoluteIso P (symbolsFunctor n)).hom ≫ 𝟙 _
  rw [(restrictSheaf P).map_id, Category.id_comp, Category.comp_id]

/-- On any test scheme where the ideals agree, relaxation is already an
isomorphism. In particular this holds on the interior. -/
theorem isIso_restrict_relax (A : CommRingCat.{u} ⥤ AddCommGrpCat.{u})
    (h : I ≤ J) (he : I.comap P.hom = J.comap P.hom) :
    IsIso ((restrictSheaf P).map (relax A h)) := by
  have hi {Y : Scheme.{u}} {L M : Y.IdealSheafData} (h : L ≤ M) (he : L = M) :
      IsIso (relax A h) := by
    subst M
    rw [relax_id]
    infer_instance
  have := hi (IdealSheafData.comap_mono P.hom h) he
  have hf : (restrictSheaf P).map (relax A h) =
      (restrictRelativeIso P A I).hom ≫ relax A (IdealSheafData.comap_mono P.hom h) ≫
        (restrictRelativeIso P A J).inv := by
    rw [← Category.assoc, ← restrictRelativeIso_relax, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [hf]
  infer_instance

theorem openInteriorMilnorIso_relax (U : X.Opens) (g : I ≤ J)
    (h : I.comap U.ι = ⊤) (hJ : J.comap U.ι = ⊤) :
    (openRestriction U).map (relax (symbolsFunctor n) g) ≫
      (openInteriorMilnorIso n U J hJ).hom = (openInteriorMilnorIso n U I h).hom :=
  interiorMilnorIso_relax (testObj U) n h g hJ

end AlgebraicGeometry.Scheme.Nisnevich
