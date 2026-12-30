/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FamilyStep
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricCases
public import Nyll.SchemeTheory.Morphisms.SmoothCurve

/-! # Primary interpolation along maps from smooth test families -/

public section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X Y Z : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsSeparated p] [QuasiCompact p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (θ : Classes p →+ T) (hc : Continuous θ)
    (q : Y ⟶ Spec (.of k)) [Smooth q] [IsSeparated q] [QuasiCompact q] [IsIntegral Y]
    (i : Y ⟶ X) [LocallyOfFiniteType i] (hi : i ≫ p = q)

omit [DiscreteTopology T] [QuasiCompact q] [IsIntegral Y] in
/-- A character on the target and the induced character on a test scheme
have the same point values on every further test. -/
theorem interpolates_mapClasses_iff [IsIntegral Z] (j : Z ⟶ Y) :
    Interpolates q (θ.comp (mapClasses q p i hi)) j ↔ Interpolates p θ (j ≫ i) := by
  unfold Interpolates Matches
  simp only [AddMonoidHom.comp_apply, mapClasses_fieldClass, Category.assoc]

include ht hc hi in
/-- Descent of interpolation along a test map, which itself need not be
étale or even dominant. Only the change of the test scheme is étale. -/
theorem interpolates_of_etale_test [IsIntegral Z] (j : Z ⟶ Y) [Etale j]
    (h : Interpolates p θ (j ≫ i)) : Interpolates p θ i := by
  apply interpolates_of_mapClasses p q i hi ht θ hc
  have h' := (interpolates_mapClasses_iff p θ q i hi j).mpr h
  exact Interpolates.etaleTrivial q (interpolates_of_etale q ht _
    (hc.comp (continuous_mapClasses _ _ _ _)) j h')

include ht hc hi in
/-- All arithmetic classes on a smooth curve can be interpolated, also
when the curve is not itself proper or finite over the target. -/
theorem interpolates_curve_test [SmoothOfRelativeDimension 1 q] : Interpolates p θ i := by
  have := SmoothOfRelativeDimension.isCurve q
  let z := Y.algClosedPointHom (Classical.arbitrary Y)
  apply interpolates_of_mapClasses p q i hi ht θ hc
  exact Interpolates.etaleTrivial q ((curve_geometricSequence q z).openCorrespondence.interpolates
    ht _ (hc.comp (continuous_mapClasses _ _ _ _)))

include ht hc in
/-- For a pointed proper curve family mapping to the ambient scheme,
interpolation along its section implies interpolation on the family. -/
theorem interpolates_family_test {ℓ : ℕ} (hℓ : ℓ.Prime) (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • θ a = 0)
    (f : Z ⟶ Y) [IsIntegral Z] [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyConnected f] (s : Y ⟶ Z) (hs : s ≫ f = 𝟙 _)
    (j : Z ⟶ X) [LocallyOfFiniteType j] (hj : j ≫ p = f ≫ q)
    (h : Interpolates p θ (s ≫ j)) : Interpolates p θ j := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  apply interpolates_of_mapClasses p (f ≫ q) j hj ht θ hc
  apply etaleTrivial_of_interpolated_section q f s hs ht _
    (hc.comp (continuous_mapClasses _ _ _ _)) hℓ (fun a => hp (mapClasses (f ≫ q) p j hj a))
  exact (interpolates_mapClasses_iff p θ (f ≫ q) j hj s).mpr h

end HigherDimensionalClassFieldTheory.Wiesend
