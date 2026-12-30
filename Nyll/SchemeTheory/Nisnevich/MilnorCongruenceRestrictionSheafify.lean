/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.OpenRestriction
public import Nyll.SchemeTheory.Nisnevich.Coefficients
public import Mathlib.CategoryTheory.Sites.CoverLifting

/-! # Sheafification of coefficients on a Nisnevich test scheme

Restriction and sheafification commute because composition with the test
map is both continuous and cocontinuous. This gives a comparison natural
in the whole family of schemes on which the coefficients are evaluated.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.EtaleCohomology (overSmallEtaleEquivalence)
open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X : Scheme.{u}} (P : X.Etale)

local notation "C" => smallEtaleCompose P.hom
local notation "J" => P.left.smallNisnevichTopology
local notation "T" => X.smallNisnevichTopology

theorem isContinuous_testCompose : (C).IsContinuous (J) (T) := by
  have := nisnevichSlice_inverse_isDenseSubsite P
  exact Functor.isContinuous_comp (overSmallEtaleEquivalence P).inverse (Over.forget P)
    _ ((T).over P) _

theorem isCocontinuous_testCompose : (C).IsCocontinuous (J) (T) := by
  have : (overSmallEtaleEquivalence P).inverse.IsCocontinuous (J) ((T).over P) :=
    ((overSmallEtaleEquivalence P).symm.toAdjunction.isCocontinuous_iff_coverPreserving
      _ _).mpr (nisnevichSlice_functor_coverPreserving P)
  exact isCocontinuous_comp (overSmallEtaleEquivalence P).inverse (Over.forget P)
    _ ((T).over P)

attribute [local instance] isContinuous_testCompose isCocontinuous_testCompose

/-- Sheafification commutes with restriction to a Nisnevich test scheme. -/
def restrictSheafification :
    presheafToSheaf (T) (AddCommGrpCat.{u + 1}) ⋙ restrictSheaf P ≅
      (Functor.whiskeringLeft _ _ (AddCommGrpCat.{u + 1})).obj (C).op ⋙
        presheafToSheaf (J) (AddCommGrpCat.{u + 1}) :=
  ((C).pushforwardContinuousSheafificationCompatibility (AddCommGrpCat.{u + 1}) (J) (T)).symm

/-- A section represented by a presheaf element restricts to the section
represented by the same element on the test scheme. -/
theorem restrictSheafification_toSheafify (F : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    Functor.whiskerLeft (C).op (toSheafify (T) F) ≫
        ((restrictSheafification P).hom.app F).hom =
      toSheafify (J) ((C).op ⋙ F) := by
  let e := (C).pushforwardContinuousSheafificationCompatibility (AddCommGrpCat.{u + 1}) (J) (T)
  change Functor.whiskerLeft (C).op (toSheafify (T) F) ≫ (e.inv.app F).hom = _
  have he : toSheafify (J) ((C).op ⋙ F) ≫ (e.hom.app F).hom =
      Functor.whiskerLeft (C).op (toSheafify (T) F) :=
    (C).toSheafify_pullbackSheafificationCompatibility (AddCommGrpCat.{u + 1}) (J) (T) F
  let e' := (sheafToPresheaf (J) AddCommGrpCat.{u + 1}).mapIso (e.app F)
  let g := toSheafify (J) ((C).op ⋙ F)
  rw [← he]
  exact (Category.assoc g e'.hom e'.inv).trans
    ((congrArg (g ≫ ·) e'.hom_inv_id).trans (Category.comp_id _))

variable (A : CommRingCat.{u} ⥤ AddCommGrpCat.{u})

/-- Restricting coefficients for a family of test schemes amounts to
precomposing the family by composition with the structure map. -/
def restrictCoefficientsIso (D : X.Etale ⥤ Scheme.{u}) :
    (restrictSheaf P).obj (((coefficients X).obj A).obj (op D)) ≅
      ((coefficients P.left).obj A).obj (op ((C) ⋙ D)) :=
  (restrictSheafification P).app (D.op ⋙ Scheme.Γ ⋙ A ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})

theorem restrictCoefficientsIso_naturality {D E : X.Etale ⥤ Scheme.{u}} (f : D ⟶ E) :
    (restrictSheaf P).map (((coefficients X).obj A).map f.op) ≫
      (restrictCoefficientsIso P A D).hom =
    (restrictCoefficientsIso P A E).hom ≫
      ((coefficients P.left).obj A).map (Functor.whiskerLeft (C) f).op :=
  (restrictSheafification P).hom.naturality
    (Functor.whiskerRight (NatTrans.op f) (Scheme.Γ ⋙ A ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}))

/-- Ordinary coefficient sheaves are unchanged on the smaller site. -/
def restrictAbsoluteIso : (restrictSheaf P).obj (absolute A X) ≅ absolute A P.left :=
  restrictCoefficientsIso P A (underlying X)

end AlgebraicGeometry.Scheme.Nisnevich
