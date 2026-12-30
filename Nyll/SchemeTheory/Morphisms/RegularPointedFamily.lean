/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.RegularMultisection
public import Nyll.SchemeTheory.Morphisms.SmoothPointedComponent
public import Nyll.SchemeTheory.Morphisms.SmoothDimensionCharts
import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-! # Pointed open subfamilies over a regular base -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {S X A : Scheme.{u}} [Nonempty A]

/-- Choose a multisection in the prescribed open, take the integral
component through it, and shrink until all fibres are geometrically
integral. The induced map of opens is étale. -/
theorem IsRegular.exists_pointed_open_subfamily (hS : IsRegular S)
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j] :
    ∃ (D V B : Scheme.{u}) (e : V ⟶ A) (l : V ⟶ D) (g : D ⟶ B) (b : B ⟶ S) (s : B ⟶ V),
      IsIntegral V ∧ IsIntegral D ∧ IsIntegral B ∧ IsAffine B ∧ Etale e ∧
      IsOpenImmersion l ∧ QuasiCompact l ∧ IsProper g ∧ SmoothOfRelativeDimension 1 g ∧
      GeometricallyConnected g ∧ Etale b ∧ e ≫ j ≫ f = l ≫ g ≫ b ∧ s ≫ l ≫ g = 𝟙 _ := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨B, b, s, _, _, _, hs⟩ := hS.exists_affine_multisection (j ≫ f)
  let σ := pullback.lift (s ≫ j) (𝟙 _) (f := f) (g := b)
    (by rw [Category.assoc, hs, Category.id_comp])
  have hB := isRegular_of_smooth b inferInstance hS
  obtain ⟨T, _, _, t, ht, ht'⟩ := hB.exists_integral_component_of_section
    (pullback.snd f b) σ (pullback.lift_snd _ _ _)
  let g := T.ι ≫ pullback.snd f b
  let i := T.ι ≫ pullback.fst f b
  have hi : i ≫ f = g ≫ b := by
    unfold g i
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hti : t ≫ i = s ≫ j := by
    unfold i
    rw [← Category.assoc, ht]
    exact pullback.lift_fst _ _ _
  have : IsProper g := by unfold g; infer_instance
  have : SmoothOfRelativeDimension 1 g := smoothOfRelativeDimension_comp 0 1 _ _
  have : Smooth g := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨O, _, hgi⟩ := Smooth.exists_geometricallyIntegral_of_section g t ht'
  have := isIntegral_of_isOpenImmersion O.ι
  obtain ⟨x⟩ := (inferInstance : Nonempty O.toScheme)
  obtain ⟨U, ha, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : O.toScheme.Opens) from trivial)
  have : Nonempty U.toScheme := ⟨⟨x, hx⟩⟩
  let p := U.ι ≫ O.ι
  let u := pullback.lift (p ≫ t) (𝟙 _) (f := g) (g := p)
    (by rw [Category.assoc, show t ≫ g = _ from ht', Category.comp_id, Category.id_comp])
  have : Nonempty ↥(pullback g p) := Nonempty.map u inferInstance
  let d := pullback.snd g p
  let m := pullback.fst g p ≫ i
  have hd := (IsPullback.of_hasPullback g (U.ι ≫ O.ι)).of_right'
    (isPullback_morphismRestrict g O).flip
  have : GeometricallyIntegral d := MorphismProperty.of_isPullback
    (P := @GeometricallyIntegral) hd hgi
  have := geometricallyConnected_of_geometricallyIrreducible d
  have hm : m ≫ f = d ≫ p ≫ b := by
    unfold m d
    rw [Category.assoc, hi, ← Category.assoc, pullback.condition, Category.assoc]
  have hum : u ≫ m = (p ≫ s) ≫ j := by
    unfold m
    rw [← Category.assoc, show u ≫ pullback.fst g p = _ from pullback.lift_fst _ _ _,
      Category.assoc, hti, ← Category.assoc]
  let a := pullback.lift (p ≫ s) u (f := j) (g := m) hum.symm
  let l := pullback.snd j m
  have : Nonempty ↥(pullback j m) := Nonempty.map a inferInstance
  have := isIntegral_of_isOpenImmersion (pullback.fst g p)
  refine ⟨_, _, _, pullback.fst j m, l, d, p ≫ b, a, isIntegral_of_isOpenImmersion l,
    inferInstance, isIntegral_of_isOpenImmersion U.ι, ha, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rw [← Category.assoc, pullback.condition, Category.assoc, hm]
  · rw [← Category.assoc, show a ≫ l = u from pullback.lift_snd _ _ _]
    exact pullback.lift_snd _ _ _

end AlgebraicGeometry
