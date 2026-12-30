/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CongruenceCohomology
public import Nyll.SchemeTheory.Nisnevich.BaseChange
public import Nyll.EtaleCohomology.Classical.MultiplicativeGroup

/-! # Sections and restriction of the Nisnevich sheaf of units

The unit presheaf on étale test schemes is already a sheaf. We compare
its reduction along a closed immersion with reduction after abelian
sheafification, keeping track of genuine units on every test scheme. -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {I J L : X.IdealSheafData}

open Stacks.EtaleCohomology (smallEtaleBaseChange)
open EtaleCohomology (etaleMultiplicativeGroupSheaf)

variable {Y : Scheme.{u}}

/-- The sheaf of units with objectwise sections, written additively. -/
def unitSheaf (X : Scheme.{u}) : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1} where
  obj := (underlying X).op ⋙ Scheme.Γ ⋙ unitsCoefficients ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}
  property := by
    let G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u} :=
      ⟨(etaleMultiplicativeGroupSheaf X).obj, Presheaf.IsSheaf.of_le
        X.smallNisnevichTopology_le_smallEtaleTopology (etaleMultiplicativeGroupSheaf X).property⟩
    exact ((sheafCompose _ AddCommGrpCat.uliftFunctor.{u + 1, u}).obj G).property

/-- The sections over a test scheme are its global units. -/
def unitSections (V : X.Etale) :
    (unitSheaf X).obj.obj (op V) ≃+ Additive ((Γ(V.left, ⊤) : Type u)ˣ) :=
  AddEquiv.ulift

theorem restriction_naturality (p : Y ⟶ X)
    (P : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) {V W : X.Etale} (f : V ⟶ W) :
    P.map f.left.op ≫ P.map (pullback.fst V.hom p).op =
      P.map (pullback.fst W.hom p).op ≫
        P.map (((smallEtaleBaseChange p).map f).left).op := by
  have h : ((smallEtaleBaseChange p).map f).left ≫ pullback.fst W.hom p =
      pullback.fst V.hom p ≫ f.left := pullback.lift_fst _ _ _
  exact (P.map_comp f.left.op (pullback.fst V.hom p).op).symm.trans
    ((congrArg (fun k : pullback V.hom p ⟶ W.left => P.map k.op) h.symm).trans
      (P.map_comp (pullback.fst W.hom p).op (((smallEtaleBaseChange p).map f).left).op))

/-- The restriction of the unit sheaf along any morphism. -/
def restrictUnits (p : Y ⟶ X) : unitSheaf X ⟶ (directImage p).obj (unitSheaf Y) := by
  let P := Scheme.Γ ⋙ unitsCoefficients ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}
  exact ⟨{ app V := P.map (pullback.fst V.unop.hom p).op
           naturality {_ _} f := restriction_naturality p P f.unop }⟩

theorem unitSections_map {V W : X.Etale} (f : V ⟶ W) (s : (unitSheaf X).obj.obj (op W)) :
    (unitSections V ((unitSheaf X).obj.map f.op s)).toMul =
      Units.map f.left.appTop.hom (unitSections W s).toMul := rfl

theorem unitSections_restrict (p : Y ⟶ X) (V : X.Etale) (s : (unitSheaf X).obj.obj (op V)) :
    (unitSections ((smallEtaleBaseChange p).obj V) ((restrictUnits p).hom.app (op V) s)).toMul =
      Units.map (pullback.fst V.hom p).appTop.hom.toMonoidHom (unitSections V s).toMul := rfl

/-- Comparison with the sheafification of the unit presheaf. -/
def unitSheafIso (X : Scheme.{u}) : unitSheaf X ≅ absolute unitsCoefficients X :=
  sheafificationIso (unitSheaf X)

/-- The sheaf of units modulo the ideal is the direct image of the
unit sheaf on the possibly nonreduced closed subscheme. -/
def closedUnitSheafIso (I : X.IdealSheafData) :
    (directImage I.subschemeι).obj (unitSheaf I.subscheme) ≅ onClosed unitsCoefficients I :=
  sheafificationIso _

theorem restrictUnits_reduce (I : X.IdealSheafData) :
    restrictUnits I.subschemeι ≫ (closedUnitSheafIso I).hom =
      (unitSheafIso X).hom ≫ reduce unitsCoefficients I := by
  ext1
  exact (sheafificationAdjunction X.smallNisnevichTopology AddCommGrpCat.{u + 1}).unit.naturality
    (restrictUnits I.subschemeι).hom

end HigherDimensionalClassFieldTheory.KatoSaito
