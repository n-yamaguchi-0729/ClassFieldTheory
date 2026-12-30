/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundVerticalNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundVerticalSource
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceGaloisFactors
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveRestriction
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundCurvePush
import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TestCharacter
import StacksFrontier.AlgebraicGeometry.Curves.InseparableFrobeniusChainAssembly

/-! # A uniform ray subgroup for vertical components of a Galois cover

Take one connected component of the restriction of a Galois cover to a
vertical curve. Its original function field supplies the factors of the
completed trace charts, and the resulting local norms yield the required
norm image in arithmetic coordinates. -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito

attribute [local instance] IsVariety.toIsIntegral

variable {X T : Scheme.{u}} {U : X.Opens} [ConnectedSpace U.toScheme]
    (W : FiniteEtale U.toScheme) [IsGalois W]
    (x : T ⟶ U.toScheme) (V : FiniteEtale T) [hV : ConnectedSpace V.left]
    (l : V.left ⟶ W.left) (hl : l ≫ W.hom = V.hom ≫ x)
    [Mono (Limits.pullback.lift l V.hom hl)]

section Factors

variable [IsIntegral T] {k : Type u} [Field k] [Finite k]
    (c : T ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

local notation "K" => T.functionField
local notation "L" => V.left.functionField

include c hl in
/-- The actual function field of a connected component of the pullback
provides every field factor in the generic fibre of the cover. -/
theorem traceChartFactors_vertical :
    let f : V.left ⟶ T := V.hom
    let _ : IsFiniteEtale f := V.prop
    let _ : Nonempty V.left := hV.toNonempty
    let _ : IsIntegral V.left := isIntegral_of_smooth_of_preconnectedSpace (f ≫ c)
    let _ : Surjective f := IsFiniteEtale.surjective f
    let _ : IsDominant f := ⟨f.surjective.denseRange⟩
    let _ : Algebra K L := (f.denseFieldMap f.denseRange).toAlgebra
    TraceChartFactors W.hom (T.fromSpecStalk (genericPoint T) ≫ x) L := by
  intro f et ne int surj dom alg
  have : SmoothOfRelativeDimension 1 (f ≫ c) := smoothOfRelativeDimension_comp 0 1 f c
  have := test_isCurve c f
  have : FiniteDimensional K L := finite_curveField (f ≫ c) c f rfl
  have : Algebra.IsSeparable K L :=
    (isSeparable_functionField_iff_residueField f).mpr inferInstance
  exact @traceChartFactors_of_curve X T U _ K L _ _ _ _ _ W _ x V l hl _
    (T.fromSpecStalk (genericPoint T)) (V.left.fromSpecStalk (genericPoint V.left))
    (verticalGenericSource_comp f) (mono_verticalGenericSource_lift f)

end Factors

/-- In common finite-field coordinates, finite pushforward is the
usual function-field norm on the two open curves. -/
theorem CurveModel.finitePush_vertical_eq_curvePush
    {S : Scheme.{u}} [IsIntegral T] [IsIntegral S]
    (v : closedPoints (Spec (.of (ULift.{u} ℤ))))
    (c : T ⟶ Spec (.of (PrimeField v))) [IsCurve (PrimeField v) c]
    [SmoothOfRelativeDimension 1 c] (f : S ⟶ T) [IsFinite f]
    [IsCurve (PrimeField v) (f ≫ c)] [SmoothOfRelativeDimension 1 (f ≫ c)] :
    (vertical v (f ≫ c)).finitePush (vertical v c) f = curvePush (f ≫ c) c f rfl := by
  apply (vertical v (f ≫ c)).continuous_hom_ext (continuous_finitePush _ _ _)
    (continuous_curvePush (f ≫ c) c f rfl)
  intro z
  rw [finitePush_cycles]
  exact (curvePush_cycles (f ≫ c) c f rfl z).symm

variable [IsIntegral T] (t : T ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
    (v : closedPoints (Spec (.of (ULift.{u} ℤ))))
    {D : Scheme.{u}} [IsIntegral D] (d : D ⟶ Spec (.of (PrimeField v)))
    [SmoothOfRelativeDimension 1 d] [IsProper d] (j : T ⟶ D) [IsOpenImmersion j]
    [IsCurve (PrimeField v) (j ≫ d)] [SmoothOfRelativeDimension 1 (j ≫ d)]
    (g : D ⟶ X) (hj : j ≫ g = x ≫ U.ι) (hg : g ⁻¹ᵁ U = j.opensRange)

include hl in
/-- Every element of the condition prescribed by the ambient trace bound
is a norm from this connected component of the vertical curve cover. -/
theorem GlobalTraceBound.vertical_mem_normSubgroup {r : ℕ} (h : GlobalTraceBound W.hom r)
    (a : CurveClasses (j ≫ d))
    (ha : a ∈ (CurveRestriction.vertical v d j g hj hg).condition (boundaryPower U r)) :
    (curveEquiv t (.vertical v (j ≫ d))).symm a ∈ normSubgroup t V := by
  let f : V.left ⟶ T := V.hom
  have : IsFiniteEtale f := V.prop
  have : Nonempty V.left := hV.toNonempty
  have : IsIntegral V.left := isIntegral_of_smooth_of_preconnectedSpace (f ≫ (j ≫ d))
  have : SmoothOfRelativeDimension 1 (f ≫ (j ≫ d)) :=
    smoothOfRelativeDimension_comp 0 1 f (j ≫ d)
  have := test_isCurve (j ≫ d) f
  apply (curveEquiv_symm_mem_normSubgroup_iff t V (.vertical v (j ≫ d))
    (.vertical v (f ≫ (j ≫ d))) a).mpr
  change a ∈ ((CurveModel.vertical v (f ≫ (j ≫ d))).finitePush (.vertical v (j ≫ d)) f).range
  rw [CurveModel.finitePush_vertical_eq_curvePush]
  exact GlobalTraceBound.vertical_rayUnits_le_curvePush_range d hj _ f rfl hg
    (traceChartFactors_vertical W x V l hl (j ≫ d)) h ha

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
