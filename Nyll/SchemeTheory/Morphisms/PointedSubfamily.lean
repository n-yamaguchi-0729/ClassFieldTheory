/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.FiniteEtaleComponent
import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-! # A pointed smooth proper subfamily over an affine étale base -/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {Y S : Scheme.{u}} [IsIntegral S] [Nonempty Y]
    (r : S ⟶ Spec (.of k)) [Smooth r]
    (p : Y ⟶ S) [IsProper p] [SmoothOfRelativeDimension 1 p]

include r in
/-- Choose one connected component after a finite étale base change on
an affine open. The map of total spaces is étale, and the new family is
proper, geometrically connected and admits a section. -/
theorem exists_pointed_subfamily :
    ∃ (C B : Scheme.{u}) (i : C ⟶ Y) (b : B ⟶ S) (f : C ⟶ B) (s : B ⟶ C),
      IsIntegral C ∧ IsIntegral B ∧ IsAffine B ∧ Etale i ∧ QuasiCompact i ∧ Etale b ∧
      IsProper f ∧ SmoothOfRelativeDimension 1 f ∧ GeometricallyConnected f ∧
      s ≫ f = 𝟙 _ ∧ i ≫ p = f ≫ b := by
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨U, _, ha, B, b, _, _, _, _, C, i, _, _, _, hgi, s, hs⟩ :=
    exists_finiteEtale_geometricallyIntegral_component r p
  let v := b ≫ U.ι
  let f := i ≫ pullback.snd p v
  let e := i ≫ pullback.fst p v
  have : IsAffine U.toScheme := ha
  have : IsAffine B := isAffine_of_isAffineHom b
  have : Etale v := by unfold v; infer_instance
  have : IsProper f := by unfold f; infer_instance
  have : GeometricallyIntegral f := hgi
  have := geometricallyConnected_of_geometricallyIrreducible f
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace f
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ v ≫ r)
  have : IsNoetherian C := ⟨⟩
  refine ⟨C, B, e, v, f, s, inferInstance, inferInstance, inferInstance, ?_, inferInstance,
    inferInstance, inferInstance, smoothOfRelativeDimension_comp 0 1 i _,
    inferInstance, hs, ?_⟩
  · unfold e
    infer_instance
  · unfold e f
    rw [Category.assoc, Category.assoc, pullback.condition]

end AlgebraicGeometry
