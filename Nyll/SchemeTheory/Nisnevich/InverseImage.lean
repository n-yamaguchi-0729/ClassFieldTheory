/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.BaseChange
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import StacksFrontier.CategoryTheory.Sites.Cohomology.LocallyQuasiCompact.ZariskiSite

/-! # Exact inverse image on small Nisnevich sites -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

open Stacks.EtaleCohomology (smallEtaleBaseChange)

variable {X Y : Scheme.{u}} (p : Y ⟶ X)

attribute [local instance] isContinuous_baseChange

/-- The inverse image left adjoint to Nisnevich direct image. -/
abbrev inverseImage :
    Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf Y.smallNisnevichTopology AddCommGrpCat.{u + 1} :=
  (smallEtaleBaseChange p).sheafPullback _
    X.smallNisnevichTopology Y.smallNisnevichTopology

/-- The adjunction between inverse and direct image. -/
def imageAdjunction : inverseImage p ⊣ directImage p :=
  (smallEtaleBaseChange p).sheafAdjunctionContinuous _
    X.smallNisnevichTopology Y.smallNisnevichTopology

/-- Inverse image is left exact because the base change functor on the
underlying categories of the small sites is representably flat. -/
theorem inverseImage_preservesFiniteLimits : PreservesFiniteLimits (inverseImage p) := by
  have : PreservesFiniteLimits ((smallEtaleBaseChange p).op.lan :
      (X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ⥤ _) := by
    refine Stacks.Topology.lan_preservesFiniteLimits_of_flat _ fun V => ?_
    have : IsFiltered (CostructuredArrow (smallEtaleBaseChange p).op V) :=
      IsFiltered.of_equivalence
        (structuredArrowOpEquivalence (smallEtaleBaseChange p) V.unop)
    have : PreservesFilteredColimitsOfSize.{u, u + 1}
        (CategoryTheory.forget AddCommGrpCat.{u + 1}) :=
      preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1, u, u + 1} _
    infer_instance
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _

/-- An injective resolution on the source gives injectives after
direct image, without any assumption on the morphism. -/
theorem directImage_preservesInjectives : (directImage p).PreservesInjectiveObjects := by
  have := inverseImage_preservesFiniteLimits p
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (imageAdjunction p)

end AlgebraicGeometry.Scheme.Nisnevich
