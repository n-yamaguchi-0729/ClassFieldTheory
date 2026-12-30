/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.GenericCurveDimension
public import StacksFrontier.AlgebraicGeometry.Morphisms.ImmersionsAndAffine.ProjectiveSpaceImmersion
import StacksFrontier.AlgebraicGeometry.Limits.ClosedImmersionModel

/-! # Compactifying an affine family together with a morphism to a proper target -/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {U X S Z : Scheme.{u}} [IsIntegral U] [IsAffine U] [IsAffine S]
    (p : X ⟶ Z) [IsProper p] (t : S ⟶ Z) (g : U ⟶ S) [LocallyOfFiniteType g]
    (j : U ⟶ X) (hj : j ≫ p = g ≫ t)

include hj in
/-- Take the scheme-theoretic image in projective space over the
base-changed target. Properness is needed only relative to `Z`. -/
theorem exists_integral_compactification_over :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ S) (a : U ⟶ Y) (b : Y ⟶ X),
      IsIntegral Y ∧ IsProper f ∧ IsOpenImmersion a ∧ QuasiCompact a ∧
        a ≫ f = g ∧ a ≫ b = j ∧ b ≫ p = f ≫ t := by
  let v := pullback.lift j g hj
  have hv : v ≫ pullback.snd p t = g := pullback.lift_snd _ _ _
  have : LocallyOfFiniteType (v ≫ pullback.snd p t) := hv.symm ▸ inferInstance
  have := locallyOfFiniteType_of_comp v (pullback.snd p t)
  have := quasiSeparatedSpace_of_quasiSeparated (pullback.snd p t)
  obtain ⟨n, i, _, hi⟩ := exists_immersion_projectiveSpace v
  let u := (ProjectiveSpace n (pullback p t) ↘ pullback p t)
  have : QuasiSeparatedSpace (ProjectiveSpace n (pullback p t)) :=
    quasiSeparatedSpace_of_quasiSeparated u
  have : QuasiCompact i := inferInstance
  let e := i.imageι ≫ u
  have he : i.toImage ≫ e = v := by
    unfold e u
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, hi]
  refine ⟨i.image, e ≫ pullback.snd p t, i.toImage, e ≫ pullback.fst p t,
    isIntegral_image_of_isIntegral i, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [← Category.assoc, he, hv]
  · rw [← Category.assoc, he]
    exact pullback.lift_fst _ _ _
  · simp only [Category.assoc, pullback.condition]

end AlgebraicGeometry
