/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.BoundarySections

/-! # Families with split boundary -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {A X S B Y V : Scheme.{u}} (f : X ⟶ S) (j : A ⟶ X)

/-- The omitted set is a finite disjoint union of sections. -/
def HasSplitBoundary : Prop :=
  ∃ (n : ℕ) (s : DisjointSections f (Set.range j)ᶜ n),
    ∀ x, x ∉ Set.range j → ∃ i, x ∈ Set.range (s.point i)

theorem preimage_range_of_isPullback {i : Y ⟶ X} {l : V ⟶ Y} {e : V ⟶ A}
    (h : IsPullback e l j i) : Set.range l = i ⁻¹' (Set.range j) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e x, congrArg (fun u => u x) h.w⟩
  · rintro ⟨x, hx⟩
    obtain ⟨v, _, hv⟩ := Scheme.exists_preimage_of_isPullback h x y hx
    exact ⟨v, hv⟩

variable {f j} {i : Y ⟶ X} {b : B ⟶ S} {g : Y ⟶ B}
    {l : V ⟶ Y} {e : V ⟶ A}

/-- A split boundary stays split under arbitrary base change. -/
theorem HasSplitBoundary.change (h : HasSplitBoundary f j) (sq : IsPullback i g f b)
    (sl : IsPullback e l j i) : HasSplitBoundary g l := by
  obtain ⟨n, s, hs⟩ := h
  let t (m : Fin n) := sq.lift (b ≫ s.point m) (𝟙 _)
    (by rw [Category.assoc, s.over, Category.comp_id, Category.id_comp])
  have ht (m) : t m ≫ i = b ≫ s.point m := sq.lift_fst _ _ _
  have ht' (m) : t m ≫ g = 𝟙 _ := sq.lift_snd _ _ _
  have he (m) (x) : i (t m x) = s.point m (b x) := congrArg (fun u => u x) (ht m)
  have hZ (m) (x) : t m x ∈ (Set.range l)ᶜ := by
    rw [preimage_range_of_isPullback _ sl, Set.mem_compl_iff, Set.mem_preimage, he]
    exact s.mem m (b x)
  have hi (x) : Function.Injective (fun m => t m x) := by
    intro m m' eq
    apply s.inj (b x)
    exact (he m x).symm.trans ((congrArg i eq).trans (he m' x))
  refine ⟨n, ⟨t, ht', hZ, hi⟩, fun y hy => ?_⟩
  rw [preimage_range_of_isPullback _ sl] at hy
  obtain ⟨m, x, hx⟩ := hs (i y) hy
  have hp : IsPullback b (t m ≫ g) (s.point m ≫ f) b := by
    rw [ht', s.over]
    exact IsPullback.id_vert b
  have ht'' := hp.of_bot (ht m).symm sq
  obtain ⟨w, _, hw⟩ := Scheme.exists_preimage_of_isPullback ht'' x y hx
  exact ⟨m, w, hw⟩

/-- Every point of a split boundary lies on a section. -/
theorem HasSplitBoundary.section (h : HasSplitBoundary f j) {x : X} (hx : x ∉ Set.range j) :
    ∃ a : S ⟶ X, a ≫ f = 𝟙 _ ∧ x ∈ Set.range a := by
  obtain ⟨n, s, hs⟩ := h
  obtain ⟨i, hi⟩ := hs x hx
  exact ⟨s.point i, s.over i, hi⟩

variable {k : Type u} [Field k] [Fintype k] [IsIntegral S]
    (r : S ⟶ Spec (.of k)) [Smooth r] (f : X ⟶ S) [IsProper f]
    [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] (j : A ⟶ X) [IsOpenImmersion j]

/-- Split the complement while retaining the original pointed open. -/
theorem exists_split_boundary (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 _) :
    ∃ (B Y : Scheme.{u}) (b : B ⟶ S) (d : ℕ) (i : Y ⟶ X) (g : Y ⟶ B),
      IsIntegral B ∧ IsAffine B ∧ Etale b ∧ IsPullback i g f (b ≫ r.frobeniusPower d) ∧
      HasSplitBoundary g (pullback.snd j i) := by
  obtain ⟨B, Y, b, d, i, g, _, _, _, sq, n, t, ht⟩ := exists_disjoint_boundary_sections r f
    (Set.range j)ᶜ j.isOpenMap.isOpen_range.isClosed_compl (s ≫ j)
    ((Category.assoc ..).trans hs) (fun x h => h (Set.mem_range_self _))
  refine ⟨B, Y, b, d, i, g, inferInstance, inferInstance, inferInstance, sq, ?_⟩
  unfold HasSplitBoundary
  rw [Scheme.Pullback.range_snd]
  exact ⟨n, t, ht⟩

end AlgebraicGeometry
