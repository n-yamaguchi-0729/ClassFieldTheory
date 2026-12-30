/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
public import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import StacksFrontier.Topology.Dimension.DimensionLEOne

/-! # Bounding disjoint boundary sections by a geometric fibre -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {X S B Y : Scheme.{u}}

/-- A finite list of sections landing in the prescribed subset and
remaining distinct at every point of the base. -/
structure DisjointSections (f : X ⟶ S) (Z : Set X) (n : ℕ) where
  /-- The section with a given index. -/
  point : Fin n → (S ⟶ X)
  /-- Each map is a section. -/
  over : ∀ i, point i ≫ f = 𝟙 _
  /-- Every section lies in the boundary. -/
  mem : ∀ i x, point i x ∈ Z
  /-- The sections are disjoint, even over nonclosed points. -/
  inj : ∀ x, Function.Injective (fun i => point i x)

variable {L : Type u} [Field L] [IsAlgClosed L] (z : Spec (.of L) ⟶ S)

private theorem exists_lift_to_geometric_point (b : B ⟶ S) [LocallyOfFiniteType b]
    (h : z (IsLocalRing.closedPoint L) ∈ Set.range b) :
    ∃ w : Spec (.of L) ⟶ B, w ≫ b = z := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨a, _, _⟩ := Scheme.Pullback.exists_preimage_pullback y _ hy
  have : Nonempty ↥(pullback b z) := ⟨a⟩
  let q := pullback.snd b z
  have := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := ↥(pullback b z)))
    isClosed_univ.isLocallyClosed
  refine ⟨pointOfClosedPoint q x hx ≫ pullback.fst b z, ?_⟩
  erw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
    Category.id_comp]

variable (f : X ⟶ S) (Z : Set X)

include z in
/-- Any geometric fibre which is met by the base change bounds the
number of disjoint boundary sections on the changed family. -/
theorem card_disjointSections_le (hfin : ((pullback.fst f z) ⁻¹' Z).Finite)
    [LocallyOfFiniteType f] {b : B ⟶ S} [LocallyOfFiniteType b]
    (hb : z (IsLocalRing.closedPoint L) ∈ Set.range b)
    {i : Y ⟶ X} {g : Y ⟶ B} (h : IsPullback i g f b) {n : ℕ}
    (s : DisjointSections g (i ⁻¹' Z) n) :
    n ≤ ((pullback.fst f z) ⁻¹' Z).ncard := by
  obtain ⟨w, hw⟩ := exists_lift_to_geometric_point z b hb
  let x := IsLocalRing.closedPoint L
  let a (m : Fin n) := w ≫ s.point m ≫ i
  have ha (m) : a m ≫ f = z := by
    unfold a
    rw [Category.assoc, Category.assoc, h.w, ← Category.assoc (s.point m), s.over,
      Category.id_comp, hw]
  let t (m : Fin n) := pullback.lift (a m) (𝟙 _) (f := f) (g := z)
    ((ha m).trans (Category.id_comp _).symm)
  have h₁ (m) : t m ≫ pullback.fst f z = a m := pullback.lift_fst _ _ _
  have h₂ (m) : t m ≫ pullback.snd f z = 𝟙 _ := pullback.lift_snd _ _ _
  have hi : Function.Injective (fun m => t m x) := by
    intro m m' e
    have ht := ext_of_apply_closedPoint_eq (pullback.snd f z) (h₂ m) (h₂ m') e
    have he : w ≫ s.point m = w ≫ s.point m' := by
      apply h.hom_ext
      · rw [Category.assoc, Category.assoc]
        exact (h₁ m).symm.trans (ht ▸ h₁ m')
      · rw [Category.assoc, s.over, Category.assoc, s.over]
    exact s.inj (w x) (congrArg (fun u => u x) he)
  have hsub : Set.range (fun m => t m x) ⊆ (pullback.fst f z) ⁻¹' Z := by
    rintro _ ⟨m, rfl⟩
    change (pullback.fst f z) (t m x) ∈ Z
    erw [← Scheme.Hom.comp_apply (t m) (pullback.fst f z), h₁]
    exact s.mem m (w x)
  simpa only [Set.ncard_range_of_injective hi, Nat.card_fin] using Set.ncard_le_ncard hsub hfin

omit [IsAlgClosed L] in
/-- A proper closed subset in a smooth geometrically connected curve
fibre is finite when a section avoids the boundary. -/
theorem finite_geometric_boundary [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyConnected f] (hZ : IsClosed Z)
    (a : S ⟶ X) (ha : a ≫ f = 𝟙 _) (he : ∀ s, a s ∉ Z) :
    ((pullback.fst f z) ⁻¹' Z).Finite := by
  let q := pullback.snd f z
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := Smooth.geometricallyIntegral_of_geometricallyConnected f
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have := QuasiCompact.compactSpace_of_compactSpace q
  have : IsNoetherian (pullback f z) := ⟨⟩
  apply Stacks.Topology.Dimension.finite_of_isClosed_of_ne_univ
    (SmoothOfRelativeDimension.topologicalKrullDim_le q 1)
    (hZ.preimage (pullback.fst f z).continuous)
  intro h
  let t := pullback.lift (z ≫ a) (𝟙 _) (f := f) (g := z)
    (by rw [Category.assoc, ha, Category.comp_id, Category.id_comp])
  let x := IsLocalRing.closedPoint L
  have hx : pullback.fst f z (t x) ∈ Z := show t x ∈ (pullback.fst f z) ⁻¹' Z from
    h.symm ▸ Set.mem_univ _
  erw [← Scheme.Hom.comp_apply t (pullback.fst f z), show t ≫ pullback.fst f z = z ≫ a from
    pullback.lift_fst _ _ _] at hx
  exact he (z x) hx

end AlgebraicGeometry
