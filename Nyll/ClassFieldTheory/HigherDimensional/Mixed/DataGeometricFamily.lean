/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataGeometricRoots
public import Nyll.SchemeTheory.Morphisms.SplitBoundary
public import Nyll.SchemeTheory.Morphisms.OpenSubfamily

/-! # Removing the split-boundary hypothesis from the primary argument -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {k : Type u} [Field k] [Finite k] {X S A : Scheme.{u}}
    [IsIntegral S] [IsAffine S] [IsIntegral A]
    (t : Spec (.of k) ⟶ Spec (.of (ULift.{u} ℤ))) [IsFinite t]
    (r : S ⟶ Spec (.of k)) [Smooth r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    {D : SplittingRule A} {ℓ : ℕ} (h : AbelianDatum (j ≫ f ≫ r ≫ t) D)
    (hℓ : ℓ.Prime) (hp : D.IsPrimary ℓ) (hu : IsUnit (ℓ : k))
    (ih : ∀ {B : Scheme.{u}} [IsIntegral B] [IsAffine B] (b : B ⟶ S) [Etale b]
      (u : B ⟶ A) [LocallyOfFiniteType u], (D.pull u).Realizable)


include hs h hℓ hp hu ih in
theorem AbelianDatum.of_geometric_family : D.Realizable := by
  let := Fintype.ofFinite k
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨B, Y, b, d, i, g, _, _, _, sq, hb⟩ := exists_split_boundary r f j s hs
  have : SmoothOfRelativeDimension 1 g :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) sq inferInstance
  have : GeometricallyConnected g :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) sq inferInstance
  have : IsProper g := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  let u := b ≫ r.frobeniusPower d
  let l := pullback.snd j i
  let e := pullback.fst j i
  obtain ⟨_, _, v, hv, -⟩ := exists_integral_pointed_lift f j sq (u ≫ s)
    (by rw [Category.assoc, hs, Category.comp_id])
  have hi : e ≫ j ≫ f ≫ r = l ≫ g ≫ b ≫ r := by
    unfold l e
    rw [← Category.assoc, pullback.condition, Category.assoc, ← Category.assoc i,
      sq.w, Category.assoc, Category.assoc, r.frobeniusPower_over]
  have : LocallyOfFiniteType (e ≫ j ≫ f ≫ r) := by rw [hi]; infer_instance
  have := locallyOfFiniteType_of_comp e (j ≫ f ≫ r)
  have H : (D.pull e).Realizable := by
    apply (h.pull (l ≫ g ≫ b ≫ r ≫ t) e).of_geometric_split t (b ≫ r) g l v hv
      hℓ (SplittingRule.IsPrimary.pull hp e) hu _ hb
    intro C _ _ c _ a _
    rw [SplittingRule.pull_comp]
    exact ih (c ≫ b) _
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
  apply h.toIsCoveringDatum.of_realizable_pull (isRegular_of_smooth_over_field (j ≫ f ≫ r)) m
  have hv' : v' ≫ e = w := pullback.lift_fst _ _ _
  have H' := SplittingRule.Realizable.pull H v'
  rw [SplittingRule.pull_comp, hv'] at H'
  unfold w at H'
  rwa [← SplittingRule.pull_comp,
    SplittingRule.HasPoints.frobenius (SplittingRule.HasPoints.pull h.points m)] at H'

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
