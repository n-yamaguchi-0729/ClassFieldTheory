/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.SmoothCurve
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RegularCompactification
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothStalk
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ProjectiveCurveFactorization
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular

/-! # Smooth completion and extension of morphisms out of a curve -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

attribute [local instance] IsVariety.toIsIntegral

/-- Choose a smooth proper completion on which every map to a proper
scheme extends. The target of the extension can have any dimension. -/
theorem exists_smooth_curve_completion {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c] :
    ∃ (C : Scheme.{u}) (d : C ⟶ Spec (.of k)) (j : X ⟶ C),
      IsCurve k d ∧ SmoothOfRelativeDimension 1 d ∧ IsProper d ∧
      IsOpenImmersion j ∧ j ≫ d = c ∧
      ∀ {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsProper p] (f : X ⟶ Y),
        f ≫ p = c → ∃ g : C ⟶ Y, g ≫ p = d ∧ j ≫ g = f := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  obtain ⟨_, C, d, j, _, hj, hc, hp, _, _, hf, hb⟩ :=
    exists_smooth_isProjectiveMorphism_compactification_of_perfectField k c
      (isRegular_of_smooth_over_field c)
  refine ⟨C, d, j, hc, smoothOfRelativeDimension_one_of_isCurve k d,
    isProper_of_isProjectiveMorphism d hp, inferInstance, hj, ?_⟩
  intro Y p _ f he
  have := LocallyOfFiniteType.isLocallyNoetherian d
  have := QuasiCompact.compactSpace_of_compactSpace d
  have : IsNoetherian C := ⟨⟩
  have hd : Dense (j.opensRange : Set C) :=
    j.opensRange.isOpen.dense ⟨_, Classical.arbitrary X, rfl⟩
  have hu : (j.isoOpensRange.inv ≫ f) ≫ p = j.opensRange.ι ≫ d := by
    rw [Category.assoc, he, ← hj, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  obtain ⟨g, hg, h⟩ := exists_extension_of_finite_compl_valuationRing_stalk d p j.opensRange
    hd hf (fun z hz => by
      have := IsCurve.isDiscreteValuationRing_stalk_of_isClosed k d (hb z hz)
      exact ⟨inferInstance, inferInstance⟩) _ hu
  refine ⟨g, hg, ?_⟩
  rw [← Scheme.Hom.isoOpensRange_hom_ι j, Category.assoc, h, Iso.hom_inv_id_assoc]

end AlgebraicGeometry
