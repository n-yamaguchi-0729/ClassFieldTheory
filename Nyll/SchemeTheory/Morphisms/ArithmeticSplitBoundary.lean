/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ArithmeticBoundarySections
public import Nyll.SchemeTheory.Morphisms.SplitBoundary
import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralDescent

/-! # Pointed changes and splitting of arithmetic curve families -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {S X A B Y : Scheme.{u}}
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j]

omit [IsProper f] in
/-- Lift a section over a change of base. Both the compact and open
total spaces stay integral over an arbitrary integral base. -/
theorem exists_integral_pointed_lift [IsIntegral B]
    {b : B ⟶ S} {i : Y ⟶ X} {g : Y ⟶ B} (sq : IsPullback i g f b)
    (s : B ⟶ A) (hs : s ≫ j ≫ f = b) :
    IsIntegral Y ∧ IsIntegral (pullback j i) ∧
      ∃ v : B ⟶ pullback j i, v ≫ pullback.snd j i ≫ g = 𝟙 _ ∧ v ≫ pullback.fst j i = s := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : Smooth g := MorphismProperty.of_isPullback (P := @Smooth) sq inferInstance
  have := Smooth.geometricallyIntegral_of_geometricallyConnected f
  have : GeometricallyIntegral g :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_flat_of_universallyOpen g
  let t := sq.lift (s ≫ j) (𝟙 _) (by rw [Category.assoc, hs, Category.id_comp])
  let v := pullback.lift s t (f := j) (g := i) (sq.lift_fst _ _ _).symm
  have : Nonempty ↥(pullback j i) := Nonempty.map v inferInstance
  refine ⟨inferInstance, isIntegral_of_isOpenImmersion (pullback.snd j i),
    v, ?_, pullback.lift_fst _ _ _⟩
  rw [← Category.assoc, show v ≫ pullback.snd j i = t from pullback.lift_snd _ _ _]
  exact sq.lift_snd _ _ _

/-- The arithmetic generic field has characteristic zero. An étale
change alone therefore splits the boundary, preserving the section. -/
theorem exists_arithmetic_split_boundary [IsIntegral S]
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsDominant r]
    (hS : IsRegular S) (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 _) :
    ∃ (B Y : Scheme.{u}) (b : B ⟶ S) (i : Y ⟶ X) (g : Y ⟶ B),
      IsIntegral B ∧ IsAffine B ∧ Etale b ∧ IsPullback i g f b ∧
      HasSplitBoundary g (pullback.snd j i) := by
  have := r.arithmetic_locallyNoetherian
  obtain ⟨B, Y, b, i, g, _, _, _, sq, n, t, ht⟩ := exists_arithmetic_boundary_sections f
    (Set.range j)ᶜ j.isOpenMap.isOpen_range.isClosed_compl (s ≫ j)
    ((Category.assoc ..).trans hs) (fun x h => h (Set.mem_range_self _)) r hS
  refine ⟨B, Y, b, i, g, inferInstance, inferInstance, inferInstance, sq, ?_⟩
  unfold HasSplitBoundary
  rw [Scheme.Pullback.range_snd]
  exact ⟨n, t, ht⟩

end AlgebraicGeometry
