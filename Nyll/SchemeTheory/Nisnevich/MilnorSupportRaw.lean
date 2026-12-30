/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportTestOpen
public import Nyll.SchemeTheory.Nisnevich.MilnorGenericTest
import Nyll.SchemeTheory.Modules.Functoriality.AffinePullbackSections

/-! # Pulling Milnor sections back to an étale test chart -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V : X.Etale}
    {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

open RingMilnor

variable {d : ℕ}

local notation "M" => milnorSections d (underlying X)
local notation "F" => absolute (symbolsFunctor d) X

/-- A raw Milnor class on the global sections of a test object. -/
def fromGlobal (U : X.Etale) (d : ℕ) :
    K Γ(U.left, ⊤) d →+ (absolute (symbolsFunctor d) X).obj.obj (op U) :=
  ((toSheafify X.smallNisnevichTopology (milnorSections d (underlying X))).app
    (op U)).hom.comp AddEquiv.ulift.symm.toAddMonoidHom

theorem fromGlobal_pull (j : V ⟶ U) (a : K Γ(U.left, ⊤) d) :
    (F).obj.map j.op (fromGlobal U d a) =
      fromGlobal V d (RingMilnor.map j.left.appTop.hom d a) :=
  ConcreteCategory.congr_hom
    ((toSheafify X.smallNisnevichTopology (M)).naturality j.op).symm (ULift.up a)

theorem fromGlobal_openInclusion (A : U.left.Opens) (a : K Γ(U.left, ⊤) d) :
    (F).obj.map (openInclusion U A).op (fromGlobal U d a) =
      milnorTestSection U A d
        (RingMilnor.map (U.left.presheaf.map (homOfLE (le_top : A ≤ ⊤)).op).hom d a) := by
  have he : A.ι.appTop = U.left.presheaf.map (homOfLE (le_top : A ≤ ⊤)).op ≫ A.topIso.inv := by
    rw [← TwoAffineOpenCover.AffineBaseChange.opens_ι_appTop_topIso_hom,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [fromGlobal_pull]
  apply congrArg (fromGlobal (openTest U A) d)
  change RingMilnor.map A.ι.appTop.hom d a =
    RingMilnor.map A.topIso.inv.hom d (RingMilnor.map
      (U.left.presheaf.map (homOfLE (le_top : A ≤ ⊤)).op).hom d a)
  rw [he, CommRingCat.hom_comp, RingMilnor.map_comp, AddMonoidHom.comp_apply]

private theorem resLE_map {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    {A : Y.Opens} {B : Z.Opens} (i : A ≤ f ⁻¹ᵁ B) (a : K Γ(Z, B) d) :
    RingMilnor.map (f.resLE B A i).appTop.hom d (RingMilnor.map B.topIso.inv.hom d a) =
      RingMilnor.map A.topIso.inv.hom d (RingMilnor.map (f.appLE B A i).hom d a) := by
  have he : B.topIso.inv ≫ (f.resLE B A i).appTop = f.appLE B A i ≫ A.topIso.inv := by
    change B.topIso.inv ≫ (f.resLE B A i).app ⊤ = _
    rw [Hom.resLE_app_top]
    exact B.topIso.inv_hom_id_assoc _
  have hh := congrArg CommRingCat.Hom.hom he
  simp only [CommRingCat.hom_comp] at hh
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← RingMilnor.map_comp,
    ← RingMilnor.map_comp, hh]

theorem testSection_onOpens (f : V ⟶ U) {A : V.left.Opens} {B : U.left.Opens}
    (i : A ≤ f.left ⁻¹ᵁ B) (a : K Γ(U.left, B) d) :
    (F).obj.map (onOpens f i).op (milnorTestSection U B d a) =
      milnorTestSection V A d (RingMilnor.map (f.left.appLE B A i).hom d a) :=
  (fromGlobal_pull (onOpens f i) (RingMilnor.map B.topIso.inv.hom d a)).trans
    (congrArg (fromGlobal (openTest V A) d) (resLE_map f.left i a))

theorem openSection_toOpen (U : X.Etale) {A : U.left.Opens} {B : X.Opens}
    (i : A ≤ U.hom ⁻¹ᵁ B) (a : K Γ(X, B) d) :
    (F).obj.map (toOpen U i).op (milnorOpenSection B d a) =
      milnorTestSection U A d (RingMilnor.map (U.hom.appLE B A i).hom d a) :=
  (fromGlobal_pull (toOpen U i) (RingMilnor.map B.topIso.inv.hom d a)).trans
    (congrArg (fromGlobal (openTest U A) d) (resLE_map U.hom i a))

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
