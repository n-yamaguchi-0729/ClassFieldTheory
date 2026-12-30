/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersPushCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurvePointEquiv
public import Nyll.SchemeTheory.Nisnevich.MilnorBranchLift

/-! # Every finite normal curve supplies admissible relations

A finite map factors through the reduced image curve and lifts to
its normalization. The norm along this lift respects the ideal pulled
back from the compactification without any change of exponent. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport CurveRestriction

attribute [local instance] isIntegral_integralComponentAt open_cycle_jacobson normalized_jacobson

variable {X : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable [IsNoetherian X] [JacobsonSpace X] (I : Modulus U)

variable {T : Scheme.{u}} [IsIntegral T] [IsNormal T]
    (i : T ⟶ X) [IsFinite i] (hd : height (genericPoint T) = 1)
    (hu : i (genericPoint T) ∈ U)

local notation "r" C:max => CurveRestriction.ofFinite q (ClosedCurve.inclusion C)
  (ClosedCurve.model C)
local notation "c" C:max => CurveRestriction.curvePoint q C (r C)
local notation "Z" C:max => integralComponentAt (Subtype.val (c C))

include hd hu in
omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNormal T] in
theorem exists_finite_curve_image :
    ∃ (C : ClosedCurve p) (k : T ⟶ (Z C).subscheme),
      IsFinite k ∧ DenseRange k ∧ k ≫ (Z C).subschemeι = i := by
  let d : PointOne X := ⟨i (genericPoint T), (height_generic_image_eq i).trans hd⟩
  obtain ⟨C, he⟩ := (curvePointEquiv q p).surjective ⟨d, hu⟩
  have he' : (c C) = d := congrArg Subtype.val he
  have hZ : (Z C) = i.ker := by
    rw [he']
    exact integralComponentAt_generic_image i
  refine ⟨C, ?_⟩
  rw [hZ]
  have : IsFinite (i.toImage ≫ i.imageι) := by rw [i.toImage_imageι]; infer_instance
  exact ⟨i.toImage, IsFinite.of_comp i.toImage i.imageι,
    (inferInstance : IsDominant i.toImage).denseRange, i.toImage_imageι⟩

include hd hu in
omit [AlgebraicGeometry.IsNoetherian X] in
theorem exists_factor_through_completion :
    ∃ (C : ClosedCurve p) (h : T ⟶ (r C).completion),
      IsFinite h ∧ DenseRange h ∧ h ≫ (r C).extension = i := by
  obtain ⟨C, k, hk, hkd, he⟩ := exists_finite_curve_image q p i hd hu
  let g := curveProjection q C (r C)
  have hg := curveProjection_isBirational q C (r C)
  refine ⟨C, liftFiniteBirational g hg k hkd, inferInstance,
    liftFiniteBirational_dense g hg k hkd, ?_⟩
  rw [← curveProjection_subschemeι q C (r C), ← Category.assoc,
    liftFiniteBirational_comp, he]

include hd hu in
theorem finiteCurveRelations_le_modulusRelations [IsNoetherian T] :
    finiteCurveRelations U I.val i ≤ modulusRelations q p I := by
  obtain ⟨C, h, hh, hhd, he⟩ := exists_factor_through_completion q p i hd hu
  have := extension_isFinite q C (r C)
  rw [modulusRelations_eq_finiteCurveRelations]
  apply le_iSup_of_le C
  rw [← finiteCurveRelations_congr _ _ _ i he]
  exact finiteCurveRelations_comp_le U I.val _ (r C).completion_height hd h hhd

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
