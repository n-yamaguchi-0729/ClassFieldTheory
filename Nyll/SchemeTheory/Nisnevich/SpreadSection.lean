/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.UniqueLifts

import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift

/-! # Isolating a section of an étale morphism

A section over a locally closed subscheme gives unique lifts of field
points after shrinking the source of the étale morphism. The assertion
keeps track of all further shrinkings of that source. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {U W Z : Scheme.{u}}

private theorem exists_lift_to_open_closed (i : Z ⟶ U) [IsClosedImmersion i] (A : Z.Opens)
    {K : Type u} [Field K] (p : Spec (.of K) ⟶ U) (h : Set.range p ⊆ Set.range (A.ι ≫ i)) :
    ∃ q : Spec (.of K) ⟶ A.toScheme, q ≫ A.ι ≫ i = p := by
  have hp : Set.range p ⊆ Set.range i := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := h ⟨x, rfl⟩
    exact ⟨A.ι a, ha⟩
  let r := IsClosedImmersion.liftOfReduced i p hp
  have hr : r ≫ i = p := IsClosedImmersion.liftOfReduced_fac _ _ _
  have hr' : Set.range r ⊆ Set.range A.ι := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := h ⟨x, rfl⟩
    exact ⟨a, i.isClosedEmbedding.injective
      (ha.trans (congrArg (fun l : Spec (.of K) ⟶ U => l x) hr).symm)⟩
  refine ⟨IsOpenImmersion.lift A.ι r hr', ?_⟩
  rw [← Category.assoc, IsOpenImmersion.lift_fac, hr]

/-- Around the image of an étale section over an open of a closed
subscheme, all field-valued lifts of the base points are unique. -/
theorem exists_uniqueFieldLifts_of_section
    (f : W ⟶ U) [Etale f] (i : Z ⟶ U) [IsClosedImmersion i]
    (A : Z.Opens) (s : A.toScheme ⟶ W) (hs : s ≫ f = A.ι ≫ i) :
    ∃ D : W.Opens, Set.range s ⊆ D ∧ ∀ D' : W.Opens, D' ≤ D →
      UniqueFieldLifts (D'.ι ≫ f) ((A.ι ≫ i) '' (s ⁻¹' (D' : Set W))) := by
  let t := pullback.lift s A.ι hs
  let r := pullback.fst f i
  let q := pullback.snd f i
  have ht : t ≫ q = A.ι := pullback.lift_snd _ _ _
  have hr : t ≫ r = s := pullback.lift_fst _ _ _
  have : Etale (t ≫ q) := by rw [ht]; infer_instance
  have : Etale t := Etale.of_comp t q
  have : Mono t := mono_of_mono_fac ht
  have : IsOpenImmersion t := IsOpenImmersion.of_flat_of_mono _
  obtain ⟨D, hD, he⟩ :=
    r.isClosedEmbedding.isInducing.isOpen_iff.mp t.isOpenEmbedding.isOpen_range
  refine ⟨⟨D, hD⟩, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    have hz : r (t z) ∈ D := Set.ext_iff.mp he (t z) |>.mpr ⟨z, rfl⟩
    exact (congrArg (fun l : A.toScheme ⟶ W => l z ∈ D) hr).mp hz
  intro D' hD' K _ p hp
  obtain ⟨b, hb⟩ := exists_lift_to_open_closed i A p
    (hp.trans (Set.image_subset_range _ _))
  have hb' : Set.range (b ≫ s) ⊆ Set.range D'.ι := by
    rw [Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    obtain ⟨a, ha, he'⟩ := hp ⟨y, rfl⟩
    have hba : a = b y := A.ι.isOpenEmbedding.injective
      (i.isClosedEmbedding.injective
        (he'.trans (congrArg (fun l : Spec (.of K) ⟶ U => l y) hb).symm))
    subst a
    exact ha
  let c := IsOpenImmersion.lift D'.ι (b ≫ s) hb'
  have hc : c ≫ D'.ι = b ≫ s := IsOpenImmersion.lift_fac _ _ _
  refine ⟨c, ?_, fun c' hc' => ?_⟩
  · change c ≫ D'.ι ≫ f = p
    rw [← Category.assoc, hc, Category.assoc, hs, hb]
  have e : (c' ≫ D'.ι) ≫ f = (b ≫ A.ι) ≫ i := by
    rw [Category.assoc, hc', Category.assoc, hb]
  let z := pullback.lift _ _ e
  have hzr : z ≫ r = c' ≫ D'.ι := pullback.lift_fst _ _ _
  have hzq : z ≫ q = b ≫ A.ι := pullback.lift_snd _ _ _
  have hz : Set.range z ⊆ Set.range t := by
    rw [← he]
    rintro _ ⟨y, rfl⟩
    change (z ≫ r) y ∈ D
    rw [hzr]
    apply hD'
    rw [← SetLike.mem_coe, ← Opens.range_ι]
    exact ⟨c' y, rfl⟩
  let a := IsOpenImmersion.lift t z hz
  have ha : a ≫ t = z := IsOpenImmersion.lift_fac _ _ _
  have hab : a = b := by
    rw [← cancel_mono A.ι, ← ht, ← Category.assoc, ha, hzq, ht]
  rw [← cancel_mono D'.ι, hc, ← hzr, ← ha, hab, Category.assoc, hr]

end AlgebraicGeometry.Scheme.Nisnevich
