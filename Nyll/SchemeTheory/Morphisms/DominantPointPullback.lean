/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Pullbacks

/-! # A fibre over a dominant point survives restriction to a nonempty open -/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

/-- If a morphism from a one-point space is dominant, it lifts to every
nonempty open. A chosen fibre of the original family then maps to the
restricted family and is still a fibre, with both maps compatible with
the inclusions. -/
theorem exists_pullback_lift_of_dominant_point
    {X Y T S B : Scheme.{u}} [Subsingleton T] [Nonempty B]
    (f : X ⟶ S) (w : T ⟶ S) [IsDominant w] (q : Y ⟶ T) (i : Y ⟶ X)
    (hi : IsPullback i q f w) (u : B ⟶ S) [IsOpenImmersion u] :
    ∃ (t : T ⟶ B) (j : Y ⟶ pullback u f),
      t ≫ u = w ∧ j ≫ pullback.snd u f = i ∧ IsPullback j q (pullback.fst u f) t := by
  obtain ⟨x, hx⟩ := w.denseRange.exists_mem_open u.isOpenEmbedding.isOpen_range
    (Set.range_nonempty _)
  have hr : Set.range w ⊆ Set.range u := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  let t := IsOpenImmersion.lift u w hr
  have ht : t ≫ u = w := IsOpenImmersion.lift_fac _ _ hr
  let j := pullback.lift (q ≫ t) i (f := u) (g := f)
    (by rw [Category.assoc, ht, hi.w])
  have hj : j ≫ pullback.snd u f = i := pullback.lift_snd _ _ _
  refine ⟨t, j, ht, hj, IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback u f).flip⟩
  rwa [hj, ht]

end AlgebraicGeometry
