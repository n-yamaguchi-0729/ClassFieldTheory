/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundGlobal
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundLocalChart
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundVerticalStalk
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundFunction
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.VerticalModulus
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayNormImage
import StacksFrontier.AlgebraicGeometry.Curves.InseparableFrobeniusChainAssembly

/-! # The uniform trace bound at the missing places of a vertical curve

The same power of the ambient boundary works simultaneously for all
places and all test curves. The factor chosen in the completed generic
fibre supplies the norm group for an actual place of the function field
of the covering curve. No tameness assumption is imposed. -/

public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicCurve IsLocalRing
open EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito

attribute [local instance] IsVariety.toIsIntegral

variable {X Y : Scheme.{u}} {U V : X.Opens} {p : Y ⟶ U.toScheme} [IsFiniteEtale p]
    {k : Type u} [Field k] {D T : Scheme.{u}} [IsIntegral D] [IsIntegral T]
    (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] [IsProper d]
    {j : T ⟶ D} [IsOpenImmersion j] [IsCurve k (j ≫ d)]
    [SmoothOfRelativeDimension 1 (j ≫ d)]
    {x : T ⟶ U.toScheme} {g : D ⟶ X} (hj : j ≫ g = x ≫ U.ι)

local notation "K" => T.functionField
local notation "b₀" => T.fromSpecStalk (genericPoint T)

section Place

variable {L : Type u} [Field L] [Algebra k L] [Algebra T.functionField L]
    [FiniteDimensional T.functionField L] [Algebra.IsSeparable T.functionField L]
    [HasPrincipalDivisors k L]
    (hKL : let _ : Algebra k T.functionField := (baseToFunctionField (j ≫ d)).toAlgebra
           IsScalarTower k T.functionField L)
    (hs : TraceChartFactors p (T.fromSpecStalk (genericPoint T) ≫ x) L)
    (z : closedPoints D)

local notation "P" => openSourcePlaceEquiv d j z

include hj hKL hs in
/-- A trace equation in the stalk of the proper curve controls the norms
at the corresponding place of the original open curve. -/
theorem exists_functionPlace_norm_of_traceGerm
    (hx : g z.val ∈ V) (f : Γ(X, V)) (hf : TraceChart p f)
    {N : ℕ} (ht : HasIntegralTrace p f N) {n : ℕ}
    (hn : traceGerm g z.val hx f ∉ maximalIdeal (D.presheaf.stalk z.val) ^ (n + 1)) :
    let _ : Algebra k K := (baseToFunctionField (j ≫ d)).toAlgebra
    let _ := hKL
    ∃ w : Place k L, ∃ hw : w.restrict K = P,
      localHigherUnitGroup (P) (2 * (n * N) + 1) ≤
        (FunctionField.IdeleGroup.localNormOver (P) w hw).range := by
  intro alg tower
  have := curveFunctionField (j ≫ d)
  let a := traceGerm g z.val hx
  let q := ((p ≫ U.ι).app (X.basicOpen f)).hom
  let := ((verticalStalkMap d j z).comp a).toAlgebra
  let := q.toAlgebra
  let := (q.comp (algebraMap Γ(X, V) Γ(X, X.basicOpen f))).toAlgebra
  have hgen : Spec.map (CommRingCat.ofHom (verticalStalkToField j z)) ≫
      D.fromSpecStalk z.val ≫ g = (b₀ ≫ x) ≫ U.ι := by
    rw [← Category.assoc, verticalStalkToField_fromSpecStalk, Category.assoc, hj,
      Category.assoc]
  obtain ⟨de, ae, hre, hde, hdb, hfree, hfin, ι, _, ⟨e⟩, b, hb, htr, hm⟩ :=
    exists_local_trace_chart hs (verticalStalkToField j z) (verticalStalkMap d j z)
      (P).adicCompletion (verticalStalkMap_comp d j z)
      (verticalStalkMap_mem_maximalIdeal_pow_iff d j z) hgen hx f hf ht hn
  exact exists_functionPlace_norm_of_integral_trace_pow_pi L (P) e f b hb htr hm

include hj hKL hs in
/-- Use the actual intersection order with the ambient boundary to
obtain the local norm condition at every omitted place. -/
theorem GlobalTraceBound.exists_functionPlace_norm {r : ℕ} (h : GlobalTraceBound p r)
    (hg : g ⁻¹ᵁ U = j.opensRange) (hz : z.val ∉ Set.range j) :
    let _ : Algebra k K := (baseToFunctionField (j ≫ d)).toAlgebra
    let _ := hKL
    ∃ w : Place k L, ∃ hw : w.restrict K = P,
      localHigherUnitGroup (P) (verticalModulus U d j g hg (boundaryPower U r) (P)) ≤
        (FunctionField.IdeleGroup.localNormOver (P) w hw).range := by
  intro alg tower
  have := SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed d z.val z.property
  obtain ⟨V, hx, f, N, n, hf, ht, hn, he⟩ :=
    h j.opensRange g hg (Set.range_nonempty j) z.val hz
  obtain ⟨w, hw, hnorm⟩ := exists_functionPlace_norm_of_traceGerm d hj hKL hs z hx f hf ht hn
  refine ⟨w, hw, ?_⟩
  rw [verticalModulus, curvePlaceModulus_apply]
  exact (localHigherUnitGroup_antitone (P) he).trans hnorm

end Place

variable [Finite k] {S : Scheme.{u}} (c : S ⟶ Spec (.of k)) [IsCurve k c]
    [SmoothOfRelativeDimension 1 c] (f : S ⟶ T) [IsFiniteEtale f] (hf : f ≫ (j ≫ d) = c)
    (hg : g ⁻¹ᵁ U = j.opensRange)
    (hs : let _ : IsDominant f := ⟨f.surjective.denseRange⟩
          let _ := (f.denseFieldMap f.denseRange).toAlgebra
          TraceChartFactors p (T.fromSpecStalk (genericPoint T) ≫ x) S.functionField)

include hj hs in
/-- The uniform trace bound implies the local norm condition for the
actual finite étale map of open curves, with the pulled-back modulus. -/
theorem GlobalTraceBound.curveBoundaryLocalNorm {r : ℕ} (h : GlobalTraceBound p r) :
    curveBoundaryLocalNorm c (j ≫ d) f hf (verticalModulus U d j g hg (boundaryPower U r)) := by
  unfold Wiesend.curveBoundaryLocalNorm
  intro surj dom src tgt ext tower fin v hv
  have := curveFunctionField c
  have := curveFunctionField (j ≫ d)
  have : Algebra.IsIntegral K S.functionField := Algebra.IsIntegral.of_finite K S.functionField
  have := essFiniteType_functionField (j ≫ d)
  have : Algebra.IsSeparable K S.functionField :=
    (isSeparable_functionField_iff_residueField f).mpr inferInstance
  obtain ⟨z, rfl⟩ := (openSourcePlaceEquiv d j).surjective v
  have hz : z.val ∉ Set.range j := (openSourcePlaceEquiv_mem_boundary_iff d j z).mp
    (Classical.byContradiction fun hn =>
      hv (exists_closedPointPlace_of_not_mem_openSourceBoundary d j _ hn))
  exact GlobalTraceBound.exists_functionPlace_norm d hj tower hs z h hg hz

include hj hs in
/-- The pulled-back ray subgroup lies in the completed norm image. -/
theorem GlobalTraceBound.vertical_rayUnits_le_curvePush_range
    {r : ℕ} (h : GlobalTraceBound p r) :
    curveRayUnits (j ≫ d) (verticalModulus U d j g hg (boundaryPower U r)) ≤
      (curvePush c (j ≫ d) f hf).range :=
  curveRayUnits_le_curvePush_range_of_localNorm c (j ≫ d) f hf _
    (GlobalTraceBound.curveBoundaryLocalNorm d hj c f hf hg hs h)

include hj hs in
/-- The pulled-back ray subgroup also has actual henselian norm lifts. -/
theorem GlobalTraceBound.vertical_rayUnits_le_henselianCurvePush_range
    {r : ℕ} (h : GlobalTraceBound p r) :
    henselianCurveRayUnits (j ≫ d) (verticalModulus U d j g hg (boundaryPower U r)) ≤
      (henselianCurvePush c (j ≫ d) f hf).toAddMonoidHom.range :=
  henselianCurveRayUnits_le_henselianCurvePush_range_of_localNorm c (j ≫ d) f hf _
    (GlobalTraceBound.curveBoundaryLocalNorm d hj c f hf hg hs h)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
