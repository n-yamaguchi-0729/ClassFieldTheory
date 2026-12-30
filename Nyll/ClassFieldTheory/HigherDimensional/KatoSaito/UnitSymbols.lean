/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.MilnorDivisorSequence
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeLift
public import Nyll.SchemeTheory.Nisnevich.MilnorGenericRelative

/-! # The unit of a relative one-symbol on a test scheme -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Order
open AlgebraicGeometry AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}}

open RingMilnor MilnorSupport

private def unitSymbolMap (X : Scheme.{u}) :
    milnorSections 1 (underlying X) ⟶ (unitSheaf X).obj :=
  CategoryTheory.Functor.whiskerLeft (underlying X).op
    (CategoryTheory.Functor.whiskerRight (CategoryTheory.Functor.whiskerLeft Scheme.Γ
      unitsIso.hom) AddCommGrpCat.uliftFunctor.{u + 1, u})

/-- The sheaf of one-symbols identified with the objectwise sheaf of units. -/
def unitSymbolIso (X : Scheme.{u}) : absolute (symbolsFunctor 1) X ≅ unitSheaf X :=
  (((coefficients X).mapIso unitsIso).app (op (underlying X))) ≪≫ (unitSheafIso X).symm

private theorem unitSymbolMap_sheafify (X : Scheme.{u}) :
    toSheafify X.smallNisnevichTopology (milnorSections 1 (underlying X)) ≫
      (unitSymbolIso X).hom.hom = unitSymbolMap X := by
  have h := toSheafify_naturality X.smallNisnevichTopology (unitSymbolMap X)
  let J := X.smallNisnevichTopology
  let d := (unitSheafIso X).inv.hom
  have e : toSheafify J (unitSheaf X).obj ≫ d = 𝟙 (unitSheaf X).obj :=
    congrArg (fun f : unitSheaf X ⟶ unitSheaf X => f.hom) (unitSheafIso X).hom_inv_id
  exact (Category.assoc (toSheafify J _) (sheafifyMap J (unitSymbolMap X)) d).symm.trans
    ((congrArg (fun f => f ≫ d) h.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun f => unitSymbolMap X ≫ f) e).trans
        (Category.comp_id _))))

theorem unitSymbolIso_fromGlobal (V : X.Etale) (a : RingMilnor.K Γ(V.left, ⊤) 1) :
    unitSections V ((unitSymbolIso X).hom.hom.app (op V) (fromGlobal V 1 a)) =
      unitsEquiv _ a :=
  congrArg (unitSections V) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (unitSymbolMap_sheafify X) (op V)) (ULift.up a))

theorem unitSymbolIso_openSection (V : X.Opens) (a : RingMilnor.K Γ(X, V) 1) :
    unitSections (testObj V)
      ((unitSymbolIso X).hom.hom.app (op (testObj V)) (milnorOpenSection V 1 a)) =
      (Units.map V.topIso.inv.hom.toMonoidHom).toAdditive (unitsEquiv _ a) :=
  (unitSymbolIso_fromGlobal (testObj V) (RingMilnor.map V.topIso.inv.hom 1 a)).trans
    (DFunLike.congr_fun (map_toUnits V.topIso.inv.hom) a)

/-- The ordinary unit associated to a section of the relative Milnor sheaf. -/
abbrev milnorToRegular (I : X.IdealSheafData) : relativeMilnor I 1 ⟶ unitSheaf X :=
  (congruenceIso I).hom ≫ congruenceInclusion I

theorem milnorToRegular_eq (I : X.IdealSheafData) :
    milnorToRegular I = kernel.ι (reduce (symbolsFunctor 1) I) ≫ (unitSymbolIso X).hom := by
  rw [milnorToRegular, congruenceIso, congruenceInclusion, ← Category.assoc,
    relativeIso_ι, Category.assoc]
  rfl

end HigherDimensionalClassFieldTheory.KatoSaito
