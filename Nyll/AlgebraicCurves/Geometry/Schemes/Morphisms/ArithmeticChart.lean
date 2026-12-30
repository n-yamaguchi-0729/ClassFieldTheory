/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.ArithmeticCompactification
public import Nyll.SchemeTheory.Morphisms.RegularPointedFamily
public import Nyll.SchemeTheory.Morphisms.ArithmeticSplitBoundary

/-! # Pointed étale charts for arithmetic curves -/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {S X : Scheme.{u}} [IsIntegral S] [IsIntegral X] [IsAffine S] [IsAffine X]
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsDominant r]
    (hS : IsRegular S) (p : X ⟶ S) [SmoothOfRelativeDimension 1 p]

include r hS in
/-- Replace an affine curve family by an étale chart with a section
and a smooth proper geometrically connected completion. -/
theorem exists_arithmetic_pointed_chart :
    ∃ (D V B : Scheme.{u}) (e : V ⟶ X) (l : V ⟶ D) (g : D ⟶ B) (b : B ⟶ S) (s : B ⟶ V),
      IsIntegral V ∧ IsIntegral D ∧ IsIntegral B ∧ IsAffine B ∧ Etale e ∧
      IsOpenImmersion l ∧ QuasiCompact l ∧ IsProper g ∧ SmoothOfRelativeDimension 1 g ∧
      GeometricallyConnected g ∧ Etale b ∧ e ≫ p = l ≫ g ≫ b ∧ s ≫ l ≫ g = 𝟙 _ := by
  obtain ⟨U, Y, A, f, j, a, _, _, _, _, _, _, _, _, _, sq⟩ :=
    exists_arithmetic_open_model r hS p
  have hU := isRegular_of_smooth U.ι inferInstance hS
  obtain ⟨D, V, B, e, l, g, b, s, _, _, _, _, _, _, _, _, _, _, _, he, hs⟩ :=
    hU.exists_pointed_open_subfamily f j
  refine ⟨D, V, B, e ≫ a, l, g, b ≫ U.ι, s, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, hs⟩
  rw [Category.assoc, sq.w, ← Category.assoc, he, Category.assoc, Category.assoc]

include r hS in
/-- One more étale change makes the entire boundary a disjoint
union of sections of the same proper smooth family. -/
theorem exists_arithmetic_split_chart :
    ∃ (D V B : Scheme.{u}) (e : V ⟶ X) (l : V ⟶ D) (g : D ⟶ B) (b : B ⟶ S) (s : B ⟶ V),
      IsIntegral V ∧ IsIntegral D ∧ IsIntegral B ∧ IsAffine B ∧ Etale e ∧
      IsOpenImmersion l ∧ QuasiCompact l ∧ IsProper g ∧ SmoothOfRelativeDimension 1 g ∧
      GeometricallyConnected g ∧ Etale b ∧ e ≫ p = l ≫ g ≫ b ∧ s ≫ l ≫ g = 𝟙 _ ∧
      HasSplitBoundary g l := by
  obtain ⟨Y, A, C, a, j, f, c, u, _, _, _, _, _, _, _, _, _, _, _, ha, hu⟩ :=
    exists_arithmetic_pointed_chart r hS p
  have : IsDominant c := ⟨c.isOpenMap.isOpen_range.dense (Set.range_nonempty c)⟩
  have hC := isRegular_of_smooth c inferInstance hS
  obtain ⟨B, D, b, i, g, _, _, _, sq, hb⟩ :=
    exists_arithmetic_split_boundary f j (c ≫ r) hC u hu
  have : Etale i := MorphismProperty.of_isPullback (P := @Etale) sq.flip inferInstance
  obtain ⟨_, _, s, hs, -⟩ := exists_integral_pointed_lift f j sq (b ≫ u)
    (by rw [Category.assoc, hu, Category.comp_id])
  refine ⟨D, _, B, pullback.fst j i ≫ a, pullback.snd j i, g, b ≫ c, s,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance,
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) sq inferInstance,
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) sq inferInstance,
    inferInstance, ?_, hs, hb⟩
  rw [Category.assoc, ha, ← Category.assoc, pullback.condition, Category.assoc,
    ← Category.assoc i, sq.w, Category.assoc]

end AlgebraicGeometry
