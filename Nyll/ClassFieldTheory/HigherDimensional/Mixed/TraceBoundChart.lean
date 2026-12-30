/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundChartFree
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBound
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! # Trace witnesses on a finite principal open cover

Let a finite étale cover of an open subscheme be given. On any affine
chart of the ambient scheme the part under that cover admits a principal
open refinement on which the actual section rings are finite free.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped TensorProduct

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed


variable {X Y : Scheme.{u}} {U V W : X.Opens}
    (p : Y ⟶ U.toScheme)

/-- A principal open on which the given cover has free section algebra.
The defining function belongs to the ambient affine chart. -/
structure TraceChart (f : Γ(X, V)) : Prop where
  /-- The ambient chart is affine. -/
  affine : IsAffineOpen V
  /-- The principal open lies in the base of the cover. -/
  le : X.basicOpen f ≤ U
  /-- Every selected chart contains a point. -/
  nonempty : (X.basicOpen f : Set X).Nonempty
  /-- The section algebra on this particular chart is free. -/
  free : FreeSections (p ≫ U.ι) (X.basicOpen f)

variable [IsFiniteEtale p]

/-- On any affine open inside the base of the cover, taking sections
of the composite with the open immersion still gives a finite étale map. -/
theorem finiteEtale_sections_of_le (hW : IsAffineOpen W) (h : W ≤ U) :
    IsAffineOpen ((p ≫ U.ι) ⁻¹ᵁ W) ∧ ((p ≫ U.ι).app W).hom.Finite ∧
      ((p ≫ U.ι).app W).hom.Etale := by
  have hi : W ≤ U.ι.opensRange := by rwa [Scheme.Opens.opensRange_ι]
  have ha := hW.preimage_of_isOpenImmersion U.ι hi
  have hb : IsAffineOpen ((p ≫ U.ι) ⁻¹ᵁ W) := ha.preimage p
  refine ⟨hb, ?_, ?_⟩
  · have := U.ι.isIso_app W hi
    exact (p.finite_app _ ha).comp (RingHom.Finite.of_surjective _
      ((asIso (U.ι.app W)).commRingCatIsoToRingEquiv.surjective))
  · rw [Scheme.Hom.app_eq_appLE]
    exact (p ≫ U.ι).etale_appLE hW hb le_rfl

/-- A point above the affine chart has a principal neighbourhood with
a free algebra, as small as any prescribed open under the cover. -/
theorem exists_traceChart_le (hV : IsAffineOpen V) (h : W ≤ U)
    (x : X) (hxV : x ∈ V) (hxW : x ∈ W) :
    ∃ f : Γ(X, V), TraceChart p f ∧ X.basicOpen f ≤ W ∧ x ∈ X.basicOpen f := by
  obtain ⟨r, hr, hx⟩ := hV.exists_basicOpen_le (⟨x, hxW⟩ : W) hxV
  have ha := hV.basicOpen r
  obtain ⟨hb, hf, he⟩ := finiteEtale_sections_of_le p ha (hr.trans h)
  obtain ⟨s, hs, hfree⟩ := exists_basicOpen_freeSections (p ≫ U.ι) ha hb hf he x hx
  obtain ⟨f, hfs⟩ := hV.basicOpen_basicOpen_is_basicOpen r s
  have hl : X.basicOpen f ≤ W := hfs.le.trans ((X.basicOpen_le s).trans hr)
  rw [← hfs] at hs hfree
  exact ⟨f, ⟨hV, hl.trans h, ⟨x, hs⟩, hfree⟩, hl, hs⟩

/-- Finite refinement of a quasi-compact open in an affine chart by
principal neighbourhoods on which the section algebra is finite free. -/
theorem exists_finite_traceCharts (hV : IsAffineOpen V) (hU : W ≤ U) (h : W ≤ V)
    (hc : IsCompact (W : Set X)) :
    ∃ s : Finset Γ(X, V), (∀ f ∈ s, TraceChart p f) ∧ (⨆ f ∈ s, X.basicOpen f) = W := by
  classical
  choose f hf hs hm using fun x : W => exists_traceChart_le p hV hU x (h x.property) x.property
  have cover : (W : Set X) ⊆ ⋃ x : W, (X.basicOpen (f x) : Set X) :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hm _⟩
  obtain ⟨s, hsub⟩ := hc.elim_finite_subcover _ (fun x => (X.basicOpen (f x)).isOpen) cover
  refine ⟨s.image f, ?_, le_antisymm ?_ ?_⟩
  · intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact hf x
  · refine iSup₂_le fun a ha => ?_
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact hs x
  · intro x hx
    obtain ⟨y, hy, hm⟩ := Set.mem_iUnion₂.mp (hsub hx)
    exact Opens.mem_iSup.mpr ⟨f y, Opens.mem_iSup.mpr ⟨Finset.mem_image_of_mem f hy, hm⟩⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
