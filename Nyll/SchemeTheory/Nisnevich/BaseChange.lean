/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.Cohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeContinuous
public import Mathlib.CategoryTheory.Sites.Pullback

/-! # Direct image for the small Nisnevich topology -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

open Stacks.EtaleCohomology (smallEtaleBaseChange)

variable {X Y : Scheme.{u}} (p : Y ⟶ X)

private theorem baseChange_lift {U V : X.Etale} (f : V ⟶ U)
    {K : Type u} [Field K] (x : Spec (.of K) ⟶ pullback U.hom p)
    (y : Spec (.of K) ⟶ V.left) (hy : y ≫ f.left = x ≫ pullback.fst _ _) :
    ∃ z : Spec (.of K) ⟶ pullback V.hom p, z ≫ ((smallEtaleBaseChange p).map f).left = x := by
  have h : y ≫ V.hom = (x ≫ pullback.snd U.hom p) ≫ p := by
    rw [← MorphismProperty.Over.w f, ← Category.assoc, hy, Category.assoc,
      pullback.condition, Category.assoc]
  let g : pullback V.hom p ⟶ pullback U.hom p := ((smallEtaleBaseChange p).map f).left
  change ∃ z : Spec (.of K) ⟶ pullback V.hom p, z ≫ g = x
  refine ⟨pullback.lift y (x ≫ pullback.snd U.hom p) h, ?_⟩
  apply pullback.hom_ext
  · have he : g ≫ pullback.fst U.hom p =
        pullback.fst V.hom p ≫ f.left := pullback.lift_fst _ _ _
    rw [Category.assoc, he, pullback.lift_fst_assoc, hy]
  · have he : g ≫ pullback.snd U.hom p =
        pullback.snd V.hom p := pullback.lift_snd _ _ _
    rw [Category.assoc, he, pullback.lift_snd]

/-- Base change of the underlying étale objects carries Nisnevich
coverings to Nisnevich coverings. -/
theorem isContinuous_baseChange :
    (smallEtaleBaseChange p).IsContinuous X.smallNisnevichTopology Y.smallNisnevichTopology := by
  rw [Functor.isContinuous_iff_coverPreserving]
  refine ⟨?_⟩
  intro U S hS K _ x
  obtain ⟨V, f, hf, y, hy⟩ := hS (x ≫ pullback.fst U.hom p)
  exact ⟨_, _, S.image_mem_functorPushforward _ hf, baseChange_lift p f x y hy⟩

attribute [local instance] isContinuous_baseChange

/-- Direct image of Nisnevich abelian sheaves. -/
abbrev directImage :
    Sheaf Y.smallNisnevichTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1} :=
  (smallEtaleBaseChange p).sheafPushforwardContinuous _
    X.smallNisnevichTopology Y.smallNisnevichTopology

end AlgebraicGeometry.Scheme.Nisnevich
