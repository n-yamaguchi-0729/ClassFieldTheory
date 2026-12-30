/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.FiniteEtaleMultisection
public import Nyll.SchemeTheory.Morphisms.SmoothPointedComponent

/-! # A component with geometrically integral fibres after an étale base change -/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {V W B D C : Scheme.{u}}

/-- Changing the base of a clopen subscheme of a fibre product preserves
both immersions and the projection to the new base. -/
theorem exists_clopen_baseChange_of_pullback
    (f : V ⟶ W) (a : B ⟶ W) (i : C ⟶ pullback f a)
    [IsOpenImmersion i] [IsClosedImmersion i]
    (u : D ⟶ B) (b : D ⟶ W) (h : u ≫ a = b) :
    let g := i ≫ pullback.snd f a
    ∃ j : pullback g u ⟶ pullback f b, IsOpenImmersion j ∧ IsClosedImmersion j ∧
      j ≫ pullback.snd f b = pullback.snd g u := by
  subst b
  intro g
  have h₁ := (IsPullback.of_hasPullback f (u ≫ a)).of_right'
    (IsPullback.of_hasPullback f a)
  have h₂ := (IsPullback.of_hasPullback (i ≫ pullback.snd f a) u).of_bot' h₁
  refine ⟨_, MorphismProperty.of_isPullback (P := @IsOpenImmersion) h₂ inferInstance,
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) h₂ inferInstance, ?_⟩
  exact h₁.lift_snd _ _ _

/-- Over a smooth integral base, a nonempty smooth family of finite type
acquires an integral clopen component with a section and geometrically
integral fibres after a finite étale cover of a nonempty affine open. -/
theorem exists_finiteEtale_geometricallyIntegral_component [IsIntegral W] [Nonempty V]
    (p : W ⟶ Spec (.of k)) [Smooth p] (f : V ⟶ W) [Smooth f] [QuasiCompact f] :
    ∃ U : W.Opens, (U : Set W).Nonempty ∧ IsAffineOpen U ∧
      ∃ (B : Scheme.{u}) (b : B ⟶ U.toScheme),
        IsIntegral B ∧ IsFinite b ∧ Etale b ∧ Surjective b ∧
        ∃ (C : Scheme.{u}) (i : C ⟶ pullback f (b ≫ U.ι)),
          IsOpenImmersion i ∧ IsClosedImmersion i ∧ IsIntegral C ∧
            GeometricallyIntegral (i ≫ pullback.snd f (b ≫ U.ι)) ∧
              ∃ σ : B ⟶ C, σ ≫ i ≫ pullback.snd f (b ≫ U.ι) = 𝟙 _ := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨U, -, B, b, s, hB, hf, he, _, hs⟩ := exists_finiteEtale_multisection p f
  let a := b ≫ U.ι
  let σ : B ⟶ pullback f a := pullback.lift s (𝟙 _) (hs.trans (Category.id_comp a).symm)
  obtain ⟨T, hc, hT, t, -, ht⟩ :=
    Smooth.exists_integral_component_of_section (a ≫ p) (pullback.snd f a) σ
      (pullback.lift_snd _ _ _)
  let g := T.ι ≫ pullback.snd f a
  obtain ⟨O, hO, hgi⟩ := Smooth.exists_geometricallyIntegral_of_section g t ht
  have : IsIntegral O.toScheme := isIntegral_of_isOpenImmersion O.ι
  obtain ⟨A, hA, ha, D, d, j, hj, hD, hfd, hed, hsd, heq⟩ :=
    exists_affine_open_finiteEtale (O.ι ≫ a)
  let u := j ≫ O.ι
  have hu : u ≫ a = d ≫ A.ι := (Category.assoc _ _ _).trans heq
  obtain ⟨i, hi, hi', hif⟩ := exists_clopen_baseChange_of_pullback f a T.ι u (d ≫ A.ι) hu
  let t' : D ⟶ pullback g u := pullback.lift (u ≫ t) (𝟙 _)
    (by rw [Category.assoc, show t ≫ g = 𝟙 _ from ht, Category.comp_id, Category.id_comp])
  have : Nonempty ↥(pullback g u) := ⟨t' (Classical.arbitrary D)⟩
  have hp := (IsPullback.of_hasPullback g (j ≫ O.ι)).of_right'
    (isPullback_morphismRestrict g O).flip
  refine ⟨A, hA, ha, D, d, hD, hfd, hed, hsd, pullback g u, i, hi, hi',
    isIntegral_of_isOpenImmersion (pullback.fst g u), ?_, t', ?_⟩
  · rw [hif]
    exact MorphismProperty.of_isPullback (P := @GeometricallyIntegral) hp hgi
  · rw [hif]
    exact pullback.lift_snd _ _ _

end AlgebraicGeometry
