/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.Site
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.AffineAnalogProper.Gabber.ZariskiLocalConstancy

/-! # The small Nisnevich site over a test object

The equivalence of categories between the slice and the small étale
category of the test object respects Nisnevich covers in both
directions, since it does not change the underlying arrows of schemes. -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.EtaleCohomology (overSmallEtaleEquivalence)

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X : Scheme.{u}}

theorem ofArrows_mem_smallNisnevich_iff {U : X.Etale} {ι : Type v} {V : ι → X.Etale}
    (g : ∀ i, V i ⟶ U) :
    Sieve.ofArrows V g ∈ X.smallNisnevichTopology U ↔
      ∀ {K : Type u} [Field K] (x : Spec (.of K) ⟶ U.left),
        ∃ (i : ι) (y : Spec (.of K) ⟶ (V i).left), y ≫ (g i).left = x := by
  constructor
  · intro h K _ x
    obtain ⟨W, f, hf, y, hy⟩ := h x
    obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff V g f).mp hf
    exact ⟨i, y ≫ a.left, (Category.assoc _ _ _).trans hy⟩
  · intro h K _ x
    obtain ⟨i, y, hy⟩ := h x
    exact ⟨V i, g i, Sieve.ofArrows_mk V g i, y, hy⟩

variable (P : X.Etale)

theorem nisnevichSlice_functor_coverPreserving :
    CoverPreserving (X.smallNisnevichTopology.over P) P.left.smallNisnevichTopology
      (overSmallEtaleEquivalence P).functor := by
  refine ⟨fun {V S} hS => ?_⟩
  obtain ⟨ι, W, g, rfl⟩ := S.exists_eq_ofArrows
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows] at hS
  rw [Sieve.functorPushforward_ofArrows]
  rw [ofArrows_mem_smallNisnevich_iff] at hS ⊢
  exact hS

theorem nisnevichSlice_inverse_coverPreserving :
    CoverPreserving P.left.smallNisnevichTopology (X.smallNisnevichTopology.over P)
      (overSmallEtaleEquivalence P).inverse := by
  refine ⟨fun {V S} hS => ?_⟩
  obtain ⟨ι, W, g, rfl⟩ := S.exists_eq_ofArrows
  rw [Sieve.functorPushforward_ofArrows, GrothendieckTopology.mem_over_iff,
    Sieve.overEquiv_ofArrows]
  rw [ofArrows_mem_smallNisnevich_iff] at hS ⊢
  exact hS

theorem nisnevichSlice_inverse_isDenseSubsite :
    (overSmallEtaleEquivalence P).inverse.IsDenseSubsite P.left.smallNisnevichTopology
      (X.smallNisnevichTopology.over P) := by
  have : (overSmallEtaleEquivalence P).functor.IsCocontinuous
      (X.smallNisnevichTopology.over P) P.left.smallNisnevichTopology :=
    ((overSmallEtaleEquivalence P).toAdjunction.isCocontinuous_iff_coverPreserving
      _ _).mpr (nisnevichSlice_inverse_coverPreserving P)
  have : (overSmallEtaleEquivalence P).inverse.IsCocontinuous
      P.left.smallNisnevichTopology (X.smallNisnevichTopology.over P) :=
    ((overSmallEtaleEquivalence P).symm.toAdjunction.isCocontinuous_iff_coverPreserving
      _ _).mpr (nisnevichSlice_functor_coverPreserving P)
  exact Equivalence.isDenseSubsite_inverse_of_isCocontinuous _ _ _

attribute [local instance] nisnevichSlice_inverse_isDenseSubsite

/-- Abelian sheaves on the slice are abelian sheaves on the test scheme. -/
def nisnevichSlice :
    Sheaf (X.smallNisnevichTopology.over P) AddCommGrpCat.{u + 1} ≌
      Sheaf P.left.smallNisnevichTopology AddCommGrpCat.{u + 1} :=
  (overSmallEtaleEquivalence P).sheafCongr _ _ _

/-- Restriction of a sheaf on the small Nisnevich site to a test object. -/
def restrictSheaf :
    Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf P.left.smallNisnevichTopology AddCommGrpCat.{u + 1} :=
  X.smallNisnevichTopology.overPullback _ P ⋙ (nisnevichSlice P).functor

end AlgebraicGeometry.Scheme.Nisnevich
