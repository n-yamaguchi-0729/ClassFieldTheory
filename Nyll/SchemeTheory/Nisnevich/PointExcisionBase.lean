/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PointExcision

/-! # Base change for the distinguished point of a Nisnevich neighbourhood -/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.Nisnevich

open MilnorSupport

variable {X Y Z T : Scheme.{u}} {f : Y ⟶ X} {g : Z ⟶ X} {a : T ⟶ Y} {b : T ⟶ Z}
    {S : Set X} {x : X} {y : Y}

theorem UniqueFieldLifts.baseChange (h : UniqueFieldLifts f S) (sq : IsPullback a b f g) :
    UniqueFieldLifts b (g ⁻¹' S) := by
  intro K _ p hp
  obtain ⟨q, hq, hu⟩ := h (p ≫ g) (by rintro _ ⟨z, rfl⟩; exact hp ⟨z, rfl⟩)
  refine ⟨sq.lift q p hq, sq.lift_snd _ _ _, fun t ht => sq.hom_ext ?_ ?_⟩
  · rw [sq.lift_fst]
    apply hu
    rw [Category.assoc, sq.w, ← Category.assoc]
    exact congrArg (fun k => k ≫ g) ht
  · rw [sq.lift_snd]
    exact ht

theorem UniqueFieldLifts.existsUnique_over (h : UniqueFieldLifts f {x}) :
    ∃! y : Y, f y = x := by
  obtain ⟨q, hq, _⟩ := h (X.fromSpecResidueField x) (X.range_fromSpecResidueField _).le
  obtain ⟨y, hy, _⟩ := exists_residue_bijective f q hq
  refine ⟨y, hy, fun z hz => ?_⟩
  have he : z ∈ f ⁻¹' ({x} : Set X) := hz
  rwa [preimage_singleton_of_unique f hy h, Set.mem_singleton_iff] at he

theorem PointExcision.over_baseChange (h : PointExcision f x y) (sq : IsPullback a b f g)
    (z : Z) (hz : g z = x) :
    ∃ t : T, a t = y ∧ b t = z ∧ UniqueFieldLifts b {z} := by
  have h' : UniqueFieldLifts b {z} :=
    (h.unique.baseChange sq).mono (Set.singleton_subset_iff.mpr hz)
  obtain ⟨t, ht, _⟩ := h'.existsUnique_over
  exact ⟨t, h.unique.existsUnique_over.unique
    ((congrArg (fun k : T ⟶ X => k t) sq.w).trans ((congrArg g ht).trans hz)) h.over, ht, h'⟩

end AlgebraicGeometry.Scheme.Nisnevich
