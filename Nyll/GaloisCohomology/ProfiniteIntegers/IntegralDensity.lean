/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.GeometricSequence

/-! # Reflecting density across a geometric reciprocity map -/

public section

namespace ClassFormation

variable {A G : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (d : A →* Multiplicative ℤ) (f : A →ₜ* G) (δ : G →ₜ* Multiplicative ZHat)
    (hδ : ∀ a, (δ (f a)).toAdd = ((d a).toAdd : ZHat))

include hδ in
omit [IsTopologicalGroup A] in
/-- Closed subgroups contain every element whose reciprocity image
lies in the closure of their image. This uses compactness only in degree zero. -/
theorem mem_of_mem_closure_reciprocity (hi : Function.Injective f)
    (hc : IsCompact (d.ker : Set A)) (H : Subgroup A) (hh : IsClosed (H : Set A))
    (x : A) (hx : f x ∈ closure (f '' (H : Set A))) : x ∈ H := by
  let r := d.comp H.subtype
  let g := f.toMonoidHom.comp H.subtype
  have hg : f x ∈ closure (Set.range g) := by
    apply closure_mono _ hx
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  have hclosed : IsClosed (r.ker.map g : Set G) := by
    have he : (r.ker.map g : Set G) = f '' ((d.ker : Set A) ∩ (H : Set A)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, ⟨hx, x.property⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hm⟩, rfl⟩
        exact ⟨⟨x, hm⟩, hx, rfl⟩
    rw [he]
    exact ((hc.inter_right hh).image f.continuous).isClosed
  suffices ∃ y : H, g y = f x by
    obtain ⟨y, hy⟩ := this
    exact (show y.val = x from hi hy) ▸ y.property
  by_cases ht : ∃ t : H, 0 < (r t).toAdd
  · obtain ⟨t, ht⟩ := ht
    obtain ⟨y, _, hy⟩ := integral_fiber_of_closed_image r g δ (fun a ↦ hδ a.val)
      ht hclosed (f x) hg _ (hδ x)
    exact ⟨y, hy⟩
  · have hle : Set.range g ⊆ (r.ker.map g : Set G) := by
      rintro _ ⟨y, rfl⟩
      refine ⟨y, Multiplicative.ext ?_, rfl⟩
      have h1 := not_lt.mp (fun h ↦ ht ⟨y, h⟩)
      have h2 := not_lt.mp (fun h ↦ ht ⟨y⁻¹, h⟩)
      rw [map_inv, toAdd_inv] at h2
      exact le_antisymm h1 (neg_nonpos.mp h2)
    obtain ⟨y, _, hy⟩ := closure_minimal hle hclosed hg
    exact ⟨y, hy⟩

include hδ in
/-- If the degree-zero part is compact and reciprocity is injective,
a subgroup mapping densely to the profinite target is itself dense.
The assertion does not require the reciprocity map to be an embedding. -/
theorem dense_of_dense_reciprocity (hi : Function.Injective f)
    (hc : IsCompact (d.ker : Set A)) (S : Subgroup A) (hd : Dense (f '' (S : Set A))) :
    Dense (S : Set A) := by
  intro x
  exact mem_of_mem_closure_reciprocity d f δ hδ hi hc S.topologicalClosure
    (Subgroup.isClosed_topologicalClosure S) x
    (closure_mono (Set.image_mono S.le_topologicalClosure) (hd _))

include hδ in
/-- The version for additive cycle maps uses the same topology on the
multiplicative type synonym. -/
theorem denseRange_of_dense_reciprocity (hi : Function.Injective f)
    (hc : IsCompact (d.ker : Set A)) {T : Type*} [AddGroup T] (t : T →+ Additive A)
    (hd : DenseRange (f.toMonoidHom.toAdditive.comp t)) : DenseRange t := by
  let S := t.toMultiplicativeLeft.range
  have he : Dense (f '' (S : Set A)) := by
    change Dense (Set.range (fun a ↦ f (t a).toMul)) at hd
    apply Dense.mono _ hd
    rintro _ ⟨x, rfl⟩
    exact ⟨(t x).toMul, ⟨Multiplicative.ofAdd x, rfl⟩, rfl⟩
  exact dense_of_dense_reciprocity d f δ hδ hi hc S he

end ClassFormation
