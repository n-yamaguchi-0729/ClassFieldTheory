/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! # Closed embeddings of families under a change of base -/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

/-- A projective morphism stays projective in an arbitrary pullback square. -/
theorem IsProjectiveMorphism.of_isPullback {Y T B A : Scheme.{u}} {π : Y ⟶ T}
    (hp : IsProjectiveMorphism π) {g : B ⟶ T} {i : A ⟶ Y} {q : A ⟶ B}
    (h : IsPullback i q π g) : IsProjectiveMorphism q := by
  obtain ⟨n, e, cl, he⟩ := hp.baseChange g
  refine ⟨n, h.isoPullback.hom ≫ e, inferInstance, ?_⟩
  rw [Category.assoc, he, h.isoPullback_hom_snd]

/-- A family of closed subschemes of `X` remains embedded in the relative
product after changing its parameter scheme. -/
theorem isClosedImmersion_lift_of_isPullback {B T W X Y Z : Scheme.{u}}
    (p : X ⟶ B) (τ : T ⟶ B) (i : Y ⟶ X) (π : Y ⟶ T)
    (hi : i ≫ p = π ≫ τ) (hc : IsClosedImmersion (pullback.lift i π hi))
    {s : W ⟶ T} {ε : Z ⟶ Y} {q : Z ⟶ W} (h : IsPullback ε q π s) :
    IsClosedImmersion (pullback.lift (ε ≫ i) q
      (f := p) (g := s ≫ τ)
      (by rw [Category.assoc, hi, ← Category.assoc, h.w, Category.assoc])) := by
  let j := pullback.lift i π hi
  let j' := pullback.lift (ε ≫ i) q (f := p) (g := s ≫ τ)
    (by rw [Category.assoc, hi, ← Category.assoc, h.w, Category.assoc])
  let u := pullback.lift (pullback.fst p (s ≫ τ)) (pullback.snd p (s ≫ τ) ≫ s)
    (f := p) (g := τ) (by rw [pullback.condition, Category.assoc])
  have hbot : IsPullback u (pullback.snd p (s ≫ τ)) (pullback.snd p τ) s := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p τ)
    rw [show u ≫ pullback.fst p τ = _ from pullback.lift_fst _ _ _]
    exact IsPullback.of_hasPullback _ _
  have htop : IsPullback ε j' j u := by
    refine IsPullback.of_bot ?_ ?_ hbot
    · rw [show j' ≫ pullback.snd p (s ≫ τ) = q from pullback.lift_snd _ _ _,
        show j ≫ pullback.snd p τ = π from pullback.lift_snd _ _ _]
      exact h
    · apply pullback.hom_ext
      · simp only [j, j', u, Category.assoc, pullback.lift_fst]
      · simp only [j, j', u, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
        exact h.w
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) htop hc

/-- The embedding of the base-changed family, in the canonical fibre product. -/
theorem isClosedImmersion_lift_baseChange {B T W X Y : Scheme.{u}}
    (p : X ⟶ B) (τ : T ⟶ B) (i : Y ⟶ X) (π : Y ⟶ T)
    (hi : i ≫ p = π ≫ τ) (hc : IsClosedImmersion (pullback.lift i π hi)) (s : W ⟶ T) :
    IsClosedImmersion (pullback.lift (pullback.fst π s ≫ i) (pullback.snd π s)
      (f := p) (g := s ≫ τ)
      (by rw [Category.assoc, hi, ← Category.assoc, pullback.condition, Category.assoc])) :=
  isClosedImmersion_lift_of_isPullback p τ i π hi hc (IsPullback.of_hasPullback π s)

end AlgebraicGeometry
