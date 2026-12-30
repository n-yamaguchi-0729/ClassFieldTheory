/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SliceAdjunction
public import Nyll.SchemeTheory.Nisnevich.OpenCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.Basic

/-! # Restriction of Nisnevich sheaves to an open subscheme -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CategoryTheory.Sheaf.Support
open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X : Scheme.{u}} {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

/-- Restriction to the small Nisnevich site of an open subscheme. -/
abbrev openRestriction (A : X.Opens) :
    Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf A.toScheme.smallNisnevichTopology AddCommGrpCat.{u + 1} :=
  restrictSheaf (testObj A)

theorem openRestriction_obj (A : X.Opens) :
    ((openRestriction A).obj F).obj = (smallEtaleCompose A.ι).op ⋙ F.obj := rfl

theorem openRestriction_map (A : X.Opens) (t : F ⟶ G) (V : A.toScheme.Etale) :
    ((openRestriction A).map t).hom.app (op V) =
      t.hom.app (op ((smallEtaleCompose A.ι).obj V)) := rfl

end AlgebraicGeometry.Scheme.Nisnevich
