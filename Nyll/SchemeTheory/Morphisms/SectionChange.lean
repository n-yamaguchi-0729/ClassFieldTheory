/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.DisjointSections

/-! # Base change and enlargement of disjoint families of sections -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.DisjointSections

variable {X S B : Scheme.{u}} {f : X ⟶ S} {Z : Set X} {n : ℕ}
    (s : DisjointSections f Z n) (b : B ⟶ S)

/-- Each of the marked sections is closed over a separated family. -/
theorem closed [IsSeparated f] (i : Fin n) : IsClosed (Set.range (s.point i)) := by
  have : IsClosedImmersion (s.point i ≫ f) := by rw [s.over]; infer_instance
  have := IsClosedImmersion.of_comp (s.point i) f
  exact (s.point i).isClosedEmbedding.isClosed_range

/-- The old sections pulled back to a new base. -/
def change : DisjointSections (pullback.snd f b) ((pullback.fst f b) ⁻¹' Z) n where
  point i := pullback.lift (b ≫ s.point i) (𝟙 _) (by
    rw [Category.assoc, s.over, Category.comp_id, Category.id_comp])
  over _ := pullback.lift_snd _ _ _
  mem i x := by
    rw [Set.mem_preimage]
    erw [← Scheme.Hom.comp_apply _ (pullback.fst f b), pullback.lift_fst]
    exact s.mem i (b x)
  inj x := by
    intro i l h
    have h' := congrArg (pullback.fst f b) h
    dsimp only at h'
    erw [← Scheme.Hom.comp_apply _ (pullback.fst f b), pullback.lift_fst,
      ← Scheme.Hom.comp_apply _ (pullback.fst f b),
      pullback.lift_fst] at h'
    exact s.inj (b x) h'

theorem change_fst (i : Fin n) :
    (s.change b).point i ≫ pullback.fst f b = b ≫ s.point i :=
  pullback.lift_fst _ _ _

/-- A section avoiding the old images increases the number of sections. -/
theorem extend (a : B ⟶ X) (ha : a ≫ f = b)
    (hZ : Set.range a ⊆ Z ∩ (⋃ i, Set.range (s.point i))ᶜ) :
    Nonempty (DisjointSections (pullback.snd f b) ((pullback.fst f b) ⁻¹' Z) (n + 1)) := by
  let t := pullback.lift a (𝟙 _) (f := f) (g := b) (ha.trans (Category.id_comp _).symm)
  have ht : t ≫ pullback.fst f b = a := pullback.lift_fst _ _ _
  have hd (x) (i) : t x ≠ (s.change b).point i x := by
    intro h
    have h' := congrArg (pullback.fst f b) h
    erw [← Scheme.Hom.comp_apply _ (pullback.fst f b), ht,
      ← Scheme.Hom.comp_apply _ (pullback.fst f b), change_fst] at h'
    exact (hZ (Set.mem_range_self x)).2 (Set.mem_iUnion.mpr ⟨i, b x, h'.symm⟩)
  refine ⟨⟨Fin.cases t (s.change b).point, ?_, ?_, ?_⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact pullback.lift_snd _ _ _
    | succ i => exact (s.change b).over i
  · intro i x
    cases i using Fin.cases with
    | zero =>
      change pullback.fst f b (t x) ∈ Z
      erw [← Scheme.Hom.comp_apply _ (pullback.fst f b), ht]
      exact (hZ (Set.mem_range_self x)).1
    | succ i => exact (s.change b).mem i x
  · intro x i l h
    cases i using Fin.cases <;> cases l using Fin.cases
    · rfl
    · exact False.elim (hd x _ h)
    · exact False.elim (hd x _ h.symm)
    · exact congrArg Fin.succ ((s.change b).inj x h)

/-- Over an open avoiding the image of the remaining boundary, the
changed sections exhaust the boundary. -/
theorem complete [IsOpenImmersion b]
    (h : Disjoint (Set.range b) (f '' (Z ∩ (⋃ i, Set.range (s.point i))ᶜ)))
    (y : ↥(pullback f b)) (hy : pullback.fst f b y ∈ Z) :
    ∃ i, y ∈ Set.range ((s.change b).point i) := by
  have e : f (pullback.fst f b y) = b (pullback.snd f b y) :=
    congrArg (fun u => u y) (pullback.condition (f := f) (g := b))
  have h' : pullback.fst f b y ∈ ⋃ i, Set.range (s.point i) := by
    by_contra hr
    exact Set.disjoint_left.mp h ⟨_, e.symm⟩ ⟨_, ⟨hy, hr⟩, rfl⟩
  obtain ⟨i, x, hx⟩ := Set.mem_iUnion.mp h'
  have ex : b (pullback.snd f b y) = x := by
    rw [← e, ← hx, ← Scheme.Hom.comp_apply, s.over]
    rfl
  refine ⟨i, pullback.snd f b y, (pullback.fst f b).isOpenEmbedding.injective ?_⟩
  erw [← Scheme.Hom.comp_apply _ (pullback.fst f b), change_fst, Scheme.Hom.comp_apply, ex]
  exact hx

end AlgebraicGeometry.DisjointSections
