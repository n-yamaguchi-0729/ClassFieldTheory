/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBranchChartCover

/-! # Existence of a chart above a normalized branch -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Additive

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}}

open Stacks.Chow

attribute [local instance] isIntegral_integralComponentAt

namespace NormalizedComponent

variable {p : X} {q : Y}

open CategoryTheory.Limits

variable [IsLocallyNoetherian X] (A : NormalizedComponent p) (f : Y ⟶ X)
    (s : A.scheme) (y : Y)

theorem exists_chart_of_pullback {P W : Scheme.{u}} (i : P ⟶ Y) [IsOpenImmersion i]
    {a : W ⟶ P} {b : W ⟶ A.scheme} [Etale b]
    (sq : IsPullback a b (i ≫ f) A.inclusion)
    (z : W) (hy : i (a z) = y) (hs : b z = s) (h : UniqueFieldLifts b {s}) :
    ∃ c : A.Chart f s y, c.Covers := by
  obtain ⟨U, hz, _, ho⟩ := exists_integral_open b (show z ∈ (⊤ : W.Opens) from trivial)
  let t : U.toScheme := ⟨z, hz⟩
  have h' : UniqueFieldLifts (U.ι ≫ b) {s} :=
    (h.restrict_open U).mono (Set.singleton_subset_iff.mpr ⟨rfl, z, hz, hs⟩)
  have he : (U.ι ≫ a ≫ i) ≫ f = (U.ι ≫ b) ≫ A.inclusion := by
    rw [Category.assoc, Category.assoc, sq.w, Category.assoc]
  let c : A.Chart f s y := {
    scheme := U
    ambient := U.ι ≫ a ≫ i
    base := U.ι ≫ b
    square := he
    integral := ho
    etale := inferInstance
    centre := t
    ambient_centre := hy
    base_centre := hs
    residue_surjective := (residue_bijective_of_unique (U.ι ≫ b) (y := t) hs h').surjective
  }
  exact ⟨c, c.covers_of_pullback i sq U.ι rfl rfl h⟩

theorem exists_chart_of_excision {P : Scheme.{u}} (i : P ⟶ Y)
    [IsOpenImmersion i] [Etale (i ≫ f)] (w : P) (hy : i w = y)
    (h : PointExcision (i ≫ f) (f y) w) (hs : A.inclusion s = f y) :
    ∃ c : A.Chart f s y, c.Covers := by
  have sq := IsPullback.of_hasPullback (i ≫ f) A.inclusion
  obtain ⟨z, hz, he, hu⟩ := h.over_baseChange sq s hs
  exact A.exists_chart_of_pullback f s y i sq z ((congrArg i hz).trans hy) he hu

end NormalizedComponent

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
