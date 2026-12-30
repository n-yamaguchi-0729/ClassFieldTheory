/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.Slice
public import Nyll.SchemeTheory.Nisnevich.Cohomology
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.CohomologyOfALocalizedSite

/-! # Exact adjunction for Nisnevich localization

Extension by zero on the localized site is exact. Transporting this
adjunction to the small Nisnevich site of an étale test scheme gives
the exact adjunction used to compare the two cohomology theories. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X : Scheme.{u}} (P : X.Etale)

/-- Extension by zero along an étale test object. -/
def extendFromTest :
    Sheaf P.left.smallNisnevichTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1} :=
  (nisnevichSlice P).inverse ⋙
    (X.smallNisnevichTopology.overPullback AddCommGrpCat.{u + 1} P).leftAdjoint

/-- Extension by zero is left adjoint to restriction. -/
def extendFromTestAdj : extendFromTest P ⊣ restrictSheaf P :=
  (nisnevichSlice P).symm.toAdjunction.comp (Adjunction.ofIsRightAdjoint
    (X.smallNisnevichTopology.overPullback AddCommGrpCat.{u + 1} P))

instance extendFromTest_isLeftAdjoint : (extendFromTest P).IsLeftAdjoint :=
  (extendFromTestAdj P).isLeftAdjoint

instance restrictSheaf_isRightAdjoint : (restrictSheaf P).IsRightAdjoint :=
  (extendFromTestAdj P).isRightAdjoint

instance extendFromTest_preservesFiniteLimits : PreservesFiniteLimits (extendFromTest P) := by
  have : PreservesFiniteLimits
      (X.smallNisnevichTopology.overPullback AddCommGrpCat.{u + 1} P).leftAdjoint :=
    leftAdjoint_preservesFiniteLimits.{u, u + 1, u + 1} X.smallNisnevichTopology P
  unfold extendFromTest
  infer_instance

instance restrictSheaf_preservesFiniteColimits : PreservesFiniteColimits (restrictSheaf P) := by
  have : PreservesFiniteColimits (X.smallNisnevichTopology.overPullback
      AddCommGrpCat.{u + 1} P) :=
    Stacks.Cohomology.LocalizedSite.preservesFiniteColimits_overPullback.{u, u + 1, u + 1}
      X.smallNisnevichTopology P
  unfold restrictSheaf
  infer_instance

instance extendFromTest_additive : (extendFromTest P).Additive := by
  have : PreservesBinaryBiproducts (extendFromTest P) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

instance restrictSheaf_additive : (restrictSheaf P).Additive := by
  have : PreservesBinaryBiproducts (restrictSheaf P) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

end AlgebraicGeometry.Scheme.Nisnevich
