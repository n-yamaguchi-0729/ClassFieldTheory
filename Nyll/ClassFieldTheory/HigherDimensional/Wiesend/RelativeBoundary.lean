/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeClasses
public import Nyll.SchemeTheory.Morphisms.RelativeCurveCompletion
import Nyll.SchemeTheory.Morphisms.ClosedPointPreimage

/-! # Missing places on the normalized closed curves with centre on the base -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open AlgebraicCurve EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] [Finite k] {X R : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (g : X ⟶ R)

omit [Finite k] in
theorem localPrincipal_eq_bot_of_mem {U D : Scheme.{u}} [IsIntegral D]
    (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] (j : U ⟶ D)
    [IsOpenImmersion j] [IsCurve k (j ≫ d)] (x : closedPoints D) (hx : x.val ∈ Set.range j) :
    localPrincipal d j x = ⊥ := by
  let _ : Algebra k U.functionField := (baseToFunctionField (j ≫ d)).toAlgebra
  let _ := curveFunctionField (j ≫ d)
  let s := U.fromSpecStalk (genericPoint U)
  have hs := fromSpecStalk_genericPoint_comp_base (j ≫ d)
  obtain ⟨u, hu⟩ := hx
  let y : closedPoints U := ⟨u, j.preimage_closedPoints_subset_closedPoints
    (a := u) (show j u ∈ closedPoints D from hu.symm ▸ x.property)⟩
  have he : x = openClosedPoint d j y := Subtype.ext hu.symm
  let v := closedPointPlace (j ≫ d)
  apply le_bot_iff.mp
  intro a ha
  change a.toMul ∈ principalImage v
    (closedPointSourcePlace d (s ≫ j) ((Category.assoc s j d).trans hs) x) at ha
  rw [he, closedPointSourcePlace_open d j s hs, closedPointSourcePlace_fromSpecStalk] at ha
  obtain ⟨b, hb, he'⟩ := ha
  change a.toMul = (1 : OpenCurveClasses v)
  rw [← he']
  have h := localHigherUnitGroup_antitone (v y) (Nat.zero_le _) hb
  rw [localHigherUnitGroup_zero] at h
  exact (QuotientGroup.eq_one_iff _).mpr (placeIdele_mem_interiorUnitClasses v y b h)

/-- A boundary point on a normalized closed curve. The relative model is
proper over the base, so its missing points are exactly the ones allowed
in the relative definition. -/
structure RelativeBoundary where
  /-- Closed curve index in the Wiesend presentation. -/
  C : ClosedCurve p
  /-- Smooth relative completion. -/
  D : Scheme.{u}
  /-- Structure map to the field. -/
  d : D ⟶ Spec (.of k)
  /-- The relative model is an integral separated curve. -/
  [model : IsCurve k d]
  /-- The model is smooth at every point. -/
  [smooth : SmoothOfRelativeDimension 1 d]
  /-- The normalized curve as an open subscheme. -/
  j : C.normalized ⟶ D
  /-- The inclusion of the normalization is open. -/
  [immersion : IsOpenImmersion j]
  /-- The given curve structure is unchanged. -/
  hj : j ≫ d = C.base
  /-- Proper structural map to the base. -/
  b : D ⟶ R
  /-- The model contains every place with centre on the base. -/
  [proper : IsProper b]
  /-- Compatibility on the open curve. -/
  hb : j ≫ b = C.inclusion ≫ g
  /-- The missing point. -/
  x : closedPoints D
  /-- No interior place is used. -/
  missing : x.val ∉ Set.range j

attribute [instance] RelativeBoundary.model RelativeBoundary.smooth RelativeBoundary.immersion
  RelativeBoundary.proper

instance (T : RelativeBoundary p g) : IsCurve k (T.j ≫ T.d) := by
  rw [T.hj]
  infer_instance

/-- Regard this normalized boundary point as a finite test. -/
def RelativeBoundary.toPlace (T : RelativeBoundary p g) : RelativePlace p g :=
  ⟨T.C.normalized, T.D, T.d, T.j, T.C.inclusion, T.C.inclusion_base.trans T.hj.symm,
    T.b, T.hb, T.x⟩

/-- Principal units only from missing places on normalized closed curves. -/
def normalizedRelativeWild : AddSubgroup (Classes p) :=
  ⨆ T : RelativeBoundary p g, (localPrincipal T.d T.j T.x).map
    (fromTest p (T.j ≫ T.d) T.C.inclusion (T.C.inclusion_base.trans T.hj.symm))

theorem normalizedRelativeWild_le : normalizedRelativeWild p g ≤ relativeWild p g := by
  apply iSup_le
  intro T
  exact le_iSup (fun t : RelativePlace p g => (localPrincipal t.d t.j t.x).map
    (fromTest p (t.j ≫ t.d) t.i t.hi)) (T.toPlace p g)

end HigherDimensionalClassFieldTheory.Wiesend
