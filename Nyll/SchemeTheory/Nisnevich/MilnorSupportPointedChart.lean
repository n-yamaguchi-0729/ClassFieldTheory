/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCentre
public import Nyll.SchemeTheory.Nisnevich.ExcisionChart

/-! # Integral pointed étale charts for degree-one classes -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V : X.Etale}
    {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

variable {x : closedPoints X} {y : U.left}

theorem Centre.restrict (h : Centre U x y) {D : U.left.Opens} (hd : y ∈ D) :
    Centre (openTest U D) x (⟨y, hd⟩ : D) := by
  refine ⟨h.over, ?_⟩
  intro L _ p hp
  obtain ⟨q, hq, hu⟩ := h.unique p hp
  have hr : Set.range q ⊆ Set.range D.ι := by
    rw [Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    have hw : q w ∈ U.hom ⁻¹' ({x.val} : Set X) :=
      hp ⟨w, congrArg (fun a : Spec (.of L) ⟶ X => a w) hq.symm⟩
    rw [h.fibre, Set.mem_singleton_iff] at hw
    exact hw.symm ▸ hd
  refine ⟨IsOpenImmersion.lift D.ι q hr, ?_, fun r e => ?_⟩
  · change IsOpenImmersion.lift D.ι q hr ≫ D.ι ≫ U.hom = p
    rw [← Category.assoc, IsOpenImmersion.lift_fac, hq]
  · apply (cancel_mono D.ι).mp
    rw [IsOpenImmersion.lift_fac]
    exact hu _ ((Category.assoc r D.ι U.hom).trans e)

/-- Remove the lifts of a prescribed finite collection of other closed points. -/
theorem Centre.shrink (h : Centre U x y) (S : Finset (closedPoints X)) :
    ∃ D : U.left.Opens, y ∈ D ∧ ∀ z ∈ S, x ≠ z → ∀ t : D, U.hom t.val ≠ z.val := by
  classical
  refine ⟨U.hom ⁻¹ᵁ punctured (S.erase x), ?_, ?_⟩
  · change U.hom y ∈ punctured (S.erase x)
    rw [h.over, closedPoint_mem_punctured]
    exact Finset.notMem_erase _ _
  intro z hz he t
  exact ((mem_punctured _ _).mp t.property z
    (Finset.mem_erase.mpr ⟨he.symm, hz⟩)).symm

/-- The lifting condition ensures that the puncture maps away from the whole support
if the test scheme avoids all the other closed points. -/
theorem Centre.outside_support (h : Centre U x y) {S : Finset (closedPoints X)}
    (he : ∀ z ∈ S, x ≠ z → ∀ t : U.left, U.hom t ≠ z.val) :
    awayPoint y ≤ U.hom ⁻¹ᵁ punctured S := by
  intro t ht
  change U.hom t ∈ punctured S
  rw [mem_punctured]
  intro z hz
  by_cases e : x = z
  · subst z
    exact (mem_punctured _ _).mp (h.outside ht) x (Finset.mem_singleton_self x)
  exact (he z hz e t).symm

variable [IsLocallyNoetherian X] [IsNormal X]

/-- A class vanishes on a pointed integral chart of the closed point. -/
theorem exists_centre_restriction (x : closedPoints X) (a : OpenH G ⊤ 1) :
    ∃ (P : X.Etale) (_ : IsIntegral P.left) (_ : NoetherianSpace P.left) (z : P.left),
      Centre P x z ∧ res G (toTop P) 1 a = 0 := by
  let T := Etale.mk (𝟙 X)
  obtain ⟨W, _, j, y, D, hy, hd, ha, h⟩ :=
    cohomology_excision_chart (U := T) x.val 0 (res G (toTop T) 1 a)
  have : Etale (show W.left ⟶ X from W.hom) := W.prop
  obtain ⟨E, he, hE, hI⟩ := exists_integral_open (X := X) (Y := W.left) W.hom hd
  obtain ⟨B, hb, hB⟩ := h E he hE
  let P := openTest W E
  let i := openInclusion W E
  have : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian (Y := X) W.hom
  have : IsNoetherian W.left := {}
  have hej : j.left = W.hom := by
    have hw := MorphismProperty.Over.w j
    change j.left ≫ 𝟙 X = W.hom at hw
    exact (Category.comp_id (show W.left ⟶ X from j.left)).symm.trans hw
  have hn : NoetherianSpace P.left := E.ι.isOpenEmbedding.isInducing.noetherianSpace
  refine ⟨P, hI, hn, (⟨y, he⟩ : E), ⟨?_, ?_⟩, ?_⟩
  · change W.hom y = x.val
    exact (congrArg (fun f : W.left ⟶ X => f y) hej.symm).trans hy
  · change UniqueFieldLifts (E.ι ≫ W.hom) {x.val}
    rw [← hej]
    apply hB.mono
    exact Set.singleton_subset_iff.mpr ⟨hb, subset_closure rfl⟩
  · have e : toTop P = i ≫ j ≫ toTop T := (terminal_open X).hom_ext _ _
    rw [e, ← res_comp, ← res_comp, ha, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
