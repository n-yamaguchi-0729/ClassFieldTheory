/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.SmoothDimensionCharts
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen

/-! # The integral component through a chart in a generically smooth family -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X S V T : Scheme.{u}}

private theorem component_through_map [ConnectedSpace T] (r : X ⟶ Spec (.of k)) [Smooth r]
    (u : T ⟶ X) :
    ∃ B : X.Opens, IsIntegral B.toScheme ∧ IsClosedImmersion B.ι ∧
      ∃ v : T ⟶ B.toScheme, v ≫ B.ι = u := by
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  have hc := Stacks.Chow.isClopen_irreducibleComponent_of_smooth r (u t)
  let B : X.Opens := ⟨irreducibleComponent (u t), hc.isOpen⟩
  have : IrreducibleSpace B.toScheme :=
    isIrreducible_iff_irreducibleSpace.mp isIrreducible_irreducibleComponent
  have hr : Set.range u.base ⊆ Set.range B.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact (isPreconnected_range u.continuous).subset_isClopen hc
      ⟨u t, ⟨t, rfl⟩, mem_irreducibleComponent⟩
  refine ⟨B, isIntegral_of_smooth_of_preconnectedSpace (B.ι ≫ r),
    IsClosedImmersion.of_isPreimmersion _ ?_, IsOpenImmersion.lift B.ι u hr,
    IsOpenImmersion.lift_fac _ _ _⟩
  rw [Scheme.Opens.range_ι]
  exact hc.isClosed

open SmoothRelativeDimensionConstancy in
/-- A family may acquire several components. Retain the one receiving
the given map, and detect its relative dimension on the original chart. -/
theorem exists_integral_curve_component [IsIntegral S] [IsIntegral T]
    (r : S ⟶ Spec (.of k)) [Smooth r]
    (p : X ⟶ S) [IsProper p] (i : V ⟶ X) [IsOpenImmersion i]
    [SmoothOfRelativeDimension 1 (i ≫ p)] (a : T ⟶ V) [Smooth (a ≫ i ≫ p)]
    (U : S.Opens) (hu : genericPoint S ∈ U) (ha : IsAffineOpen U) [Smooth (pullback.snd p U.ι)] :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ U.toScheme) (l : Y ⟶ X) (A : T.Opens) (v : A.toScheme ⟶ Y),
      IsIntegral Y ∧ IsOpenImmersion l ∧ IsProper g ∧ SmoothOfRelativeDimension 1 g ∧
      (A : Set T).Nonempty ∧ g ≫ U.ι = l ≫ p ∧ v ≫ l = A.ι ≫ a ≫ i := by
  let d := a ≫ i ≫ p
  let A := d ⁻¹ᵁ U
  have hA : (A : Set T).Nonempty := by
    obtain ⟨_, hx, x, rfl⟩ := (U.isOpen.dense ⟨_, hu⟩).exists_mem_open
      d.isOpenMap.isOpen_range (Set.range_nonempty _)
    exact ⟨x, hx⟩
  have : Nonempty A.toScheme := hA.to_subtype
  have := isIntegral_of_isOpenImmersion A.ι
  let u := pullback.lift (A.ι ≫ a ≫ i) (d ∣_ U)
    (by rw [Category.assoc, Category.assoc, morphismRestrict_ι]) (f := p) (g := U.ι)
  obtain ⟨B, _, _, v, hv⟩ := component_through_map (pullback.snd p U.ι ≫ U.ι ≫ r) u
  let l := B.ι ≫ pullback.fst p U.ι
  let g := B.ι ≫ pullback.snd p U.ι
  have he : g ≫ U.ι = l ≫ p := by
    unfold g l
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hl : v ≫ l = A.ι ≫ a ≫ i := by
    unfold l
    rw [← Category.assoc, hv]
    exact pullback.lift_fst _ _ _
  refine ⟨B.toScheme, g, l, A, v, inferInstance, inferInstance, inferInstance, ?_, hA, he, hl⟩
  have : IsAffine U.toScheme := ha
  have : Nonempty ↥(pullback i l) := by
    let b := pullback.lift (A.ι ≫ a) v ((Category.assoc _ _ _).trans hl.symm)
    exact ⟨b (Classical.arbitrary A.toScheme)⟩
  apply smoothOfRelativeDimension_of_irreducible_of_isOpenImmersion g 1 (pullback.snd i l)
  have : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension.{u} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @SmoothOfRelativeDimension 1)
  apply morphismProperty_of_comp_isOpenImmersion (@SmoothOfRelativeDimension 1) _ U.ι
  rw [Category.assoc, he, ← Category.assoc, ← pullback.condition, Category.assoc]
  exact smoothOfRelativeDimension_comp 0 1 _ _

end AlgebraicGeometry
