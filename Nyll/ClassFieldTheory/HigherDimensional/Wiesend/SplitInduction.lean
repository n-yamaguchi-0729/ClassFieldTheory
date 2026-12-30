/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenInduction
public import Nyll.SchemeTheory.Morphisms.SplitBoundary
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # Reduction of the interpolation problem to split open families -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] (ht : IsAddTorsion T)
    (θ : Classes p →+ T) (hθ : Continuous θ)

/-- The pointed-family test restricted to affine bases and disjoint
sections at infinity. -/
def SplitFamilyStep : Prop :=
  ∀ n, AffineTests p θ n →
  ∀ {S Y A : Scheme.{u}} [IsIntegral S] [IsAffine S] [IsIntegral Y] [IsIntegral A]
    (r : S ⟶ Spec (.of k)) [SmoothOfRelativeDimension n r] [IsSeparated r] [QuasiCompact r]
    (f : Y ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ Y) [IsOpenImmersion j] [QuasiCompact j], HasSplitBoundary f j →
    ∀ (s : S ⟶ A), s ≫ j ≫ f = 𝟙 S →
    ∀ (a : A ⟶ X), a ≫ p = j ≫ f ≫ r →
      (∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S),
        θ (fieldClass p ((w ≫ s) ≫ a)) = 0) → Interpolates p θ a

variable [DiscreteTopology T] (step : SplitFamilyStep p θ)

include ht hθ step in
/-- First split the horizontal boundary. The relative Frobenius from
the étale base change lets us descend interpolation. -/
theorem SplitFamilyStep.openFamilyStep : OpenFamilyStep p θ := by
  let := Fintype.ofFinite k
  intro n ih S Y A _ _ _ r _ _ _ f _ _ _ j _ _ s hs a ha hσ
  have : Smooth r := SmoothOfRelativeDimension.smooth n r
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : LocallyOfFiniteType (a ≫ p) := by rw [ha]; infer_instance
  have := LocallyOfFiniteType.of_comp this
  obtain ⟨B, D, b, d, i, g, _, _, _, sq, hb⟩ := exists_split_boundary r f j s hs
  have : SmoothOfRelativeDimension 1 g :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) sq inferInstance
  have : GeometricallyConnected g :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) sq inferInstance
  have : IsProper g := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  have : Smooth g := SmoothOfRelativeDimension.smooth 1 g
  have := GeometricallyConnected.connectedSpace g g.isOpenMap
  have := isIntegral_of_smooth_of_preconnectedSpace (g ≫ b ≫ r)
  let u := b ≫ r.frobeniusPower d
  let t := sq.lift (u ≫ s ≫ j) (𝟙 _)
    (by rw [Category.assoc, Category.assoc s, hs, Category.comp_id, Category.id_comp])
  let l := pullback.snd j i
  let e := pullback.fst j i
  let v := pullback.lift (u ≫ s) t (f := j) (g := i)
    ((Category.assoc ..).trans (sq.lift_fst _ _ _).symm)
  have : Nonempty ↥(pullback j i) := Nonempty.map v inferInstance
  have := isIntegral_of_isOpenImmersion l
  have hv : v ≫ l ≫ g = 𝟙 _ := by
    rw [← Category.assoc, show v ≫ l = t from pullback.lift_snd _ _ _]
    exact sq.lift_snd _ _ _
  have hi : (e ≫ a) ≫ p = l ≫ g ≫ b ≫ r := by
    unfold l e
    rw [Category.assoc, ha, ← Category.assoc, pullback.condition, Category.assoc,
      ← Category.assoc i, sq.w, Category.assoc, Category.assoc, r.frobeniusPower_over]
  have : SmoothOfRelativeDimension n (b ≫ r) := by
    simpa only [zero_add] using smoothOfRelativeDimension_comp 0 n b r
  have h' := step n ih (b ≫ r) g l hb v hv (e ≫ a) hi (by
    intro F _ _ w
    rw [← Category.assoc _ e, Category.assoc w, show v ≫ e = u ≫ s from pullback.lift_fst _ _ _,
      ← Category.assoc w]
    exact hσ (w ≫ u))
  obtain ⟨Y', V, m, l', g', _, _, _, _, _, _, _, _, _, hm, _⟩ :=
    exists_pointed_open_change r f j b (b ≫ s) (by rw [Category.assoc, hs, Category.comp_id])
  let q := m ≫ j ≫ f ≫ r
  let w := q.frobeniusPower d ≫ m
  have hw : (w ≫ j) ≫ f = (l' ≫ g') ≫ u := by
    unfold w u
    rw [Category.assoc, Category.assoc, q.frobeniusPower_naturality r, hm, Category.assoc,
      Category.assoc, Category.assoc]
  let t' := sq.lift (w ≫ j) (l' ≫ g') hw
  let v' := pullback.lift w t' (f := j) (g := i) (sq.lift_fst _ _ _).symm
  apply interpolates_of_etale_test p ht θ hθ (j ≫ f ≫ r) a ha m
  apply Interpolates.of_frobeniusPower p q (m ≫ a) (n := d)
  have hv' : v' ≫ e = w := pullback.lift_fst _ _ _
  rw [← Category.assoc]
  change Interpolates p θ (w ≫ a)
  rw [← hv', Category.assoc]
  exact h'.comp v'

end HigherDimensionalClassFieldTheory.Wiesend
