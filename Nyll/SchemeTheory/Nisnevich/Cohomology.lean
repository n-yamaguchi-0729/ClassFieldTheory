/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.Site
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf

/-! # Abelian sheaf cohomology on the small Nisnevich site -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

/-- Abelian sheaves on the Nisnevich site form a Grothendieck category.
The coefficient universe accommodates all objects of the small site. -/
theorem smallNisnevichGrothendieck (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u + 1} (Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) := by
  have : EssentiallySmall.{u + 1} X.Etale := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

end AlgebraicGeometry.Scheme
