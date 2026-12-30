/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.PointedSubfamily
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # Geometrically connected subfamilies meeting a given open -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X S A B : Scheme.{u}} [IsIntegral S] [IsIntegral X] [Nonempty A]
    (r : S ⟶ Spec (.of k)) [Smooth r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]

include r in
/-- The étale change of total space is dominant, so the restriction
to the prescribed open is still nonempty and integral. -/
theorem exists_geometric_open_subfamily :
    ∃ (Y V D : Scheme.{u}) (e : V ⟶ A) (l : V ⟶ Y) (g : Y ⟶ D) (b : D ⟶ S),
      IsIntegral V ∧ IsIntegral Y ∧ IsIntegral D ∧ IsAffine D ∧ Etale e ∧
      IsOpenImmersion l ∧ QuasiCompact l ∧ IsProper g ∧ SmoothOfRelativeDimension 1 g ∧
      GeometricallyConnected g ∧ Etale b ∧ e ≫ j ≫ f = l ≫ g ≫ b := by
  obtain ⟨Y, D, i, b, g, _, _, _, _, _, _, _, _, _, _, _, he⟩ := exists_pointed_subfamily r f
  have hd := j.isOpenMap.isOpen_range.dense (Set.range_nonempty j)
  obtain ⟨_, ⟨x, hx⟩, y, hy⟩ := hd.exists_mem_open i.isOpenMap.isOpen_range (Set.range_nonempty i)
  obtain ⟨v, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := i)
    x y (hx.trans hy.symm)
  have : Nonempty ↥(pullback j i) := ⟨v⟩
  refine ⟨Y, pullback j i, D, pullback.fst j i, pullback.snd j i, g, b,
    isIntegral_of_isOpenImmersion (pullback.snd j i), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_⟩
  rw [← Category.assoc, pullback.condition, Category.assoc, he]

variable [GeometricallyConnected f] [IsIntegral B] (b : B ⟶ S) [Etale b] (s : B ⟶ A)
    (hs : s ≫ j ≫ f = b)

include r hs in
omit [IsIntegral S] [IsIntegral X] [Nonempty A] in
/-- Promote an étale multisection of the open to a section, keeping
the smooth proper model of the fibres. -/
theorem exists_pointed_open_change :
    ∃ (Y V : Scheme.{u}) (e : V ⟶ A) (l : V ⟶ Y) (g : Y ⟶ B) (t : B ⟶ V),
      IsIntegral V ∧ IsIntegral Y ∧ Etale e ∧ IsOpenImmersion l ∧ QuasiCompact l ∧
      IsProper g ∧ SmoothOfRelativeDimension 1 g ∧ GeometricallyConnected g ∧
      e ≫ j ≫ f = l ≫ g ≫ b ∧ t ≫ l ≫ g = 𝟙 _ ∧ t ≫ e = s := by
  let g := pullback.fst b f
  let i := pullback.snd b f
  let l := pullback.snd j i
  let e := pullback.fst j i
  let u := pullback.lift (𝟙 B) (s ≫ j) (f := b) (g := f)
    (by rw [Category.id_comp, Category.assoc, hs])
  let t := pullback.lift s u (f := j) (g := i) (pullback.lift_snd _ _ _).symm
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := isIntegral_of_smooth_of_preconnectedSpace (g ≫ b ≫ r)
  have : Nonempty ↥(pullback j i) := Nonempty.map t inferInstance
  refine ⟨_, _, e, l, g, t, isIntegral_of_isOpenImmersion l, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_,
    pullback.lift_fst _ _ _⟩
  · rw [← Category.assoc, pullback.condition, Category.assoc, ← pullback.condition]
  · have ht : t ≫ l = u := pullback.lift_snd _ _ _
    rw [← Category.assoc, ht]
    exact pullback.lift_fst _ _ _

end AlgebraicGeometry
