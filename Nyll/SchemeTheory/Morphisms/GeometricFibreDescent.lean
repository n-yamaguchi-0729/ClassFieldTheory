/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Nyll.SchemeTheory.Morphisms.GeometricDescent
public import Nyll.SchemeTheory.FiniteEtale.Basic
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Reduced
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Cancellation

/-! # Descent of geometrically integral fibres in a finite étale diagram -/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {X Y Z B : Scheme.{u}}

private theorem integral_of_integral_cover (p : X ⟶ Y) [Flat p] [Surjective p]
    [IsIntegral X] : IsIntegral Y := by
  have : IsReduced Y := isReduced_of_flat_of_surjective p
  have : IrreducibleSpace Y := p.surjective.irreducibleSpace p.continuous
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

/-- Geometric integrality descends on the source of a morphism along
a faithfully flat map, without a properness assumption on the family. -/
theorem GeometricallyIntegral.of_comp_flat_surjective (p : X ⟶ Y) (f : Y ⟶ Z)
    [Flat p] [Surjective p] (h : GeometricallyIntegral (p ≫ f)) : GeometricallyIntegral f := by
  rw [geometricallyIntegral_iff] at h ⊢
  intro K _ y P fst snd H
  have : IsIntegral (pullback p fst) := h y (pullback.fst p fst)
    (pullback.snd p fst ≫ snd) ((IsPullback.of_hasPullback p fst).paste_vert H)
  exact integral_of_integral_cover (pullback.snd p fst)

/-- Geometric integrality is detected after a surjective base change. -/
theorem GeometricallyIntegral.of_baseChange_surjective (f : Y ⟶ Z) (b : B ⟶ Z)
    [Surjective b] (h : GeometricallyIntegral (pullback.fst b f)) : GeometricallyIntegral f := by
  let : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{u}) (IsIntegral ·) :=
    ⟨fun e he ↦
      have : IsIntegral _ := he
      IsIntegral.of_isIso e.hom⟩
  let : (geometrically (IsIntegral ·)).DescendsAlong
      (@Surjective : MorphismProperty Scheme.{u}) :=
    geometrically_descendsAlong_surjective _ (fun X Y p _ _ hp ↦ by
      have : IsIntegral X := hp
      exact integral_of_integral_cover p)
  exact ⟨MorphismProperty.of_isPullback_of_descendsAlong
    (P := geometrically (IsIntegral ·)) (Q := @Surjective) (IsPullback.of_hasPullback b f)
    (inferInstanceAs (Surjective b)) h.geometrically_isIntegral⟩

/-- If the pullback of a finite étale base cover is connected, it suffices
to have a finite étale cover of the total space mapping to the base cover
with geometrically integral fibres. The square need not be cartesian. -/
theorem GeometricallyIntegral.of_finiteEtale_square [Nonempty X] (f : Y ⟶ Z) (b : B ⟶ Z)
    [IsFinite b] [Etale b] [Surjective b] [ConnectedSpace ↑(pullback b f)]
    (p : X ⟶ Y) [IsFinite p] [Etale p] (d : X ⟶ B) [GeometricallyIntegral d]
    (e : d ≫ b = p ≫ f) : GeometricallyIntegral f := by
  let l : X ⟶ pullback b f := pullback.lift d p e
  have hl : l ≫ pullback.snd b f = p := pullback.lift_snd _ _ _
  have : IsFinite (l ≫ pullback.snd b f) := hl.symm ▸ ‹IsFinite p›
  have : IsFinite l := IsFinite.of_comp l (pullback.snd b f)
  have : Etale l := etale_of_etale_over l hl
  have : Surjective l :=
    ⟨Set.range_eq_univ.mp <| IsClopen.eq_univ
      ⟨l.isClosedMap.isClosed_range, l.isOpenMap.isOpen_range⟩ (Set.range_nonempty _)⟩
  apply GeometricallyIntegral.of_baseChange_surjective f b
  apply GeometricallyIntegral.of_comp_flat_surjective l
  rw [show l ≫ pullback.fst b f = d from pullback.lift_fst _ _ _]
  infer_instance

end AlgebraicGeometry
