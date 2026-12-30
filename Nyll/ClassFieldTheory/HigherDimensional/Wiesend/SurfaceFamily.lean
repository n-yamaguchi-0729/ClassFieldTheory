/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveFamilyKernel
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FamilyStep
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.PrimaryDescent
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricCases
import Nyll.SchemeTheory.Morphisms.FiniteEtaleComponent

/-! # Reciprocity for varieties covered étale locally by a family of proper curves -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X Y S : Scheme.{u}} [IsIntegral X] [IsIntegral S]
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsSeparated p] [QuasiCompact p]
    (z : Spec (.of Ω) ⟶ X) (j : Y ⟶ X) [Etale j]
    (r : S ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 r]
    (f : Y ⟶ S) [IsProper f] (he : f ≫ r = j ≫ p)

include he in
/-- A smooth proper family of curves supplies both a curve with open
image and effective primary characters. No assumption on sections,
connectedness of the geometric fibres or projectivity is required. -/
theorem curve_family_criteria [Nonempty Y] [SmoothOfRelativeDimension 1 f] :
    HasOpenCurve p z ∧ PrimaryTrivial p := by
  have : Smooth r := SmoothOfRelativeDimension.smooth 1 r
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨U, _, ha, B, b, _, _, _, _, C, i, _, _, _, hgi, s, hs⟩ :=
    exists_finiteEtale_geometricallyIntegral_component r f
  let u := b ≫ U.ι
  let g := i ≫ Limits.pullback.snd f u
  let e := i ≫ Limits.pullback.fst f u ≫ j
  have : IsAffine U.toScheme := ha
  have : IsAffine B := isAffine_of_isAffineHom b
  have : Etale u := by unfold u; infer_instance
  have : Etale e := by unfold e; infer_instance
  have : Smooth g := by unfold g; infer_instance
  have : IsProper g := by unfold g; infer_instance
  have : GeometricallyIntegral g := hgi
  have := geometricallyConnected_of_geometricallyIrreducible g
  have : SmoothOfRelativeDimension 1 g := smoothOfRelativeDimension_comp 0 1 i _
  have : SmoothOfRelativeDimension 1 (u ≫ r) := smoothOfRelativeDimension_comp 0 1 u r
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace g
  have := LocallyOfFiniteType.isLocallyNoetherian (e ≫ p)
  have : IsNoetherian C := ⟨⟩
  have hcomm : g ≫ u ≫ r = e ≫ p := by
    unfold g e
    rw [Category.assoc, ← Category.assoc (Limits.pullback.snd f u), ← Limits.pullback.condition,
      Category.assoc, he, Category.assoc, Category.assoc]
  constructor
  · apply hasOpenCurve_of_finite_kernel p z e (u ≫ r) g hcomm
    intro L K _ _ _ _ v a
    exact finite_abelian_kernel_curve_family (u ≫ r) g v a
  · have := SmoothOfRelativeDimension.isCurve (u ≫ r)
    let a := B.algClosedPointHom (Classical.arbitrary B)
    apply primaryTrivial_of_etale p (g ≫ u ≫ r) e hcomm.symm
    apply primaryTrivial_of_section (u ≫ r) g s hs
    exact (curve_geometricSequence (u ≫ r) a).openCorrespondence.primaryTrivial

include he in
/-- Kerz–Schmidt 8.2 in relative dimension one, with smoothness of the
family imposed only on a nonempty part of the base. -/
theorem curve_family_reciprocity (U : S.Opens) [Nonempty (f ⁻¹ᵁ U).toScheme]
    [SmoothOfRelativeDimension 1 (f ∣_ U)] :
    ComponentSequence p z ∧ OpenCorrespondence p z := by
  have : Nonempty U.toScheme := ⟨(f ∣_ U) (Classical.arbitrary _)⟩
  have := isIntegral_of_isOpenImmersion U.ι
  have : SmoothOfRelativeDimension 1 (U.ι ≫ r) := smoothOfRelativeDimension_comp 0 1 U.ι r
  obtain ⟨ho, h⟩ := curve_family_criteria p z ((f ⁻¹ᵁ U).ι ≫ j) (U.ι ≫ r) (f ∣_ U)
    (by rw [← Category.assoc, morphismRestrict_ι, Category.assoc, he, Category.assoc])
  have hc := ho.openCorrespondence h
  exact ⟨ho.componentSequence hc, hc⟩

end HigherDimensionalClassFieldTheory.Wiesend
