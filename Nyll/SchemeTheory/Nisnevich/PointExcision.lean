/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportFieldLifts
public import Nyll.SchemeTheory.Nisnevich.Punctures
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! # Excision near a point closure

An étale neighbourhood may be an isomorphism over only a dense open
part of a point closure. The field-valued lifting condition there is
stable under shrinking the source around the lifted point. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

open MilnorSupport

variable {X Y Z : Scheme.{u}} {f : Y ⟶ X} {S : Set X} {x : X} {y : Y}

theorem UniqueFieldLifts.post_open (h : UniqueFieldLifts f S)
    (j : X ⟶ Z) [IsOpenImmersion j] : UniqueFieldLifts (f ≫ j) (j '' S) := by
  intro K _ p hp
  have hr : Set.range p ⊆ Set.range j := hp.trans (Set.image_subset_range _ _)
  let q := IsOpenImmersion.lift j p hr
  have hq : q ≫ j = p := IsOpenImmersion.lift_fac _ _ _
  have hs : Set.range q ⊆ S := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, he⟩ := hp ⟨z, rfl⟩
    have h' : j (q z) = p z := congrArg (fun a : Spec (.of K) ⟶ Z => a z) hq
    exact (j.isOpenEmbedding.injective (he.trans h'.symm)) ▸ hw
  obtain ⟨l, hl, hu⟩ := h q hs
  refine ⟨l, ?_, fun t ht => hu t ?_⟩
  · change l ≫ f ≫ j = p
    rw [← Category.assoc, hl, hq]
  · change t ≫ f = q
    change t ≫ f ≫ j = p at ht
    rw [← cancel_mono j, Category.assoc, ht, hq]

theorem UniqueFieldLifts.of_comp (j : X ⟶ Z) [Mono j] {T : Set Z}
    (h : UniqueFieldLifts (f ≫ j) T) : UniqueFieldLifts f (j ⁻¹' T) := by
  intro K _ p hp
  obtain ⟨q, hq, hu⟩ := h (p ≫ j) (by rintro _ ⟨z, rfl⟩; exact hp ⟨z, rfl⟩)
  refine ⟨q, (cancel_mono j).mp ((Category.assoc _ _ _).trans hq), fun l hl => hu l ?_⟩
  change l ≫ f ≫ j = p ≫ j
  change l ≫ f = p at hl
  rw [← Category.assoc, hl]

theorem UniqueFieldLifts.restrict_open (h : UniqueFieldLifts f S) (D : Y.Opens) :
    UniqueFieldLifts (D.ι ≫ f) (S ∩ f '' (D : Set Y)) := by
  intro K _ p hp
  obtain ⟨q, hq, hu⟩ := h p (hp.trans Set.inter_subset_left)
  have hr : Set.range q ⊆ Set.range D.ι := by
    rw [Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, he⟩ := (hp ⟨z, rfl⟩).2
    have h' : q z ∈ f ⁻¹' ({p z} : Set X) := congrArg (fun a : Spec (.of K) ⟶ X => a z) hq
    rw [preimage_singleton_of_unique f he (h.mono
      (Set.singleton_subset_iff.mpr (hp ⟨z, rfl⟩).1)), Set.mem_singleton_iff] at h'
    exact h'.symm ▸ hw
  refine ⟨IsOpenImmersion.lift D.ι q hr, ?_, fun t ht => ?_⟩
  · change IsOpenImmersion.lift D.ι q hr ≫ D.ι ≫ f = p
    rw [← Category.assoc, IsOpenImmersion.lift_fac, hq]
  · rw [← cancel_mono D.ι, IsOpenImmersion.lift_fac]
    exact hu _ ((Category.assoc _ _ _).trans ht)

/-- A lift with excision over an open part of the point closure. -/
structure PointExcision (f : Y ⟶ X) (x : X) (y : Y) : Prop where
  /-- The distinguished point lies over the given point. -/
  over : f y = x
  /-- Excision holds on a neighbourhood, along the closure. -/
  neighbourhood : ∃ U : X.Opens, x ∈ U ∧ UniqueFieldLifts f ((U : Set X) ∩ closure {x})

theorem PointExcision.unique (h : PointExcision f x y) : UniqueFieldLifts f {x} := by
  obtain ⟨U, hx, hu⟩ := h.neighbourhood
  exact hu.mono (Set.singleton_subset_iff.mpr ⟨hx, subset_closure rfl⟩)

theorem PointExcision.preimage (h : PointExcision f x y) [Etale f] :
    f ⁻¹ᵁ awayPoint x = awayPoint y := by
  have he := f.isOpenMap.preimage_closure_eq_closure_preimage f.continuous ({x} : Set X)
  rw [preimage_singleton_of_unique f h.over h.unique] at he
  apply SetLike.coe_injective
  exact congrArg (fun s : Set Y => sᶜ) he

theorem PointExcision.shrink (h : PointExcision f x y) [Etale f] (D : Y.Opens) (hy : y ∈ D) :
    PointExcision (D.ι ≫ f) x ⟨y, hy⟩ := by
  obtain ⟨U, hx, hu⟩ := h.neighbourhood
  let V : X.Opens := ⟨_, f.isOpenMap _ D.isOpen⟩
  refine ⟨h.over, U ⊓ V, ⟨hx, y, hy, h.over⟩, (hu.restrict_open D).mono ?_⟩
  exact fun _ hz => ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩

end AlgebraicGeometry.Scheme.Nisnevich
