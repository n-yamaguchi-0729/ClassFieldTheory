/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClassicalCurve

/-! # The ordinary idèle classes of the function field and the cohomological group -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicCurve
open EtaleFundamentalGroups.Inertia

namespace HigherDimensionalClassFieldTheory.KatoSaito.Curve

open Wiesend ProCGroups.InverseSystems Topology AlgebraicGeometry.FiniteEtale

attribute [local instance] IsVariety.toIsIntegral curveRayAddCommGroup
  discreteTopology_curveRayClasses instAddCommGroupAddInverseLimit

variable {k : Type u} [Field k] {D T : Scheme.{u}} [IsIntegral D] [IsIntegral T]
    (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : T ⟶ D) [IsOpenImmersion j] [IsCurve k (j ≫ d)]
    [SmoothOfRelativeDimension 1 (j ≫ d)]

variable [Finite k]

local notation "V" => j.opensRange
local notation "c" => j ≫ d
local notation "m" I:max => curvePlaceModulus d j I
local notation "hm" I:max => curvePlaceModulus_interior d j I
local notation "B" => boundaryPower V
local notation "S" => powerSystem V 1

open EtaleFundamentalGroups FunctionField.RayClass LocalClassFieldTheory

local notation "K" => T.functionField
local notation "v" => closedPointPlace c
local notation "A" => FunctionField.IdeleClassGroup k K

/-- Multiplicative idèle classes modulo interior units, with their quotient topology. -/
def ideleEquiv :
    let _ : Algebra k K := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    OpenCurveClasses v ≃ₜ* Multiplicative (classGroup V 1) := by
  intro alg fld
  let g := classGroupEquiv d j
  exact
    { toMulEquiv := g.toAddEquiv.toMultiplicative
      continuous_toFun := g.continuous
      continuous_invFun := g.symm.continuous }

/-- The canonical projection from the full global idèle class group. -/
def ideleClass :
    let _ : Algebra k K := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    A →ₜ* Multiplicative (classGroup V 1) := by
  intro alg fld
  exact
    { toMonoidHom := (ideleEquiv d j).toMulEquiv.toMonoidHom.comp (toOpenCurveClasses v)
      continuous_toFun := (ideleEquiv d j).continuous.comp QuotientGroup.continuous_mk }

theorem ideleEquiv_symm_ideleClass :
    let _ : Algebra k K := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    ∀ x : A, (ideleEquiv d j).symm (ideleClass d j x) = toOpenCurveClasses v x := by
  intro alg fld x
  exact (ideleEquiv d j).symm_apply_apply _

theorem ideleClass_wiesend :
    let _ : Algebra k K := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    ∀ x : A, (ideleClass d j x).toAdd = wiesendEquiv d j (fromIdeleClass c x).toAdd := by
  intro alg fld x
  rw [wiesendEquiv, ContinuousAddEquiv.trans_apply, fromIdeleClass_apply,
    ContinuousAddEquiv.apply_symm_apply]
  rfl

theorem ideleClass_ker :
    let _ : Algebra k K := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    (ideleClass d j).toMonoidHom.ker = interiorUnitClasses v := by
  intro alg fld
  ext x
  change ideleClass d j x = 1 ↔ _
  rw [← (ideleEquiv d j).symm.injective.eq_iff, map_one, ideleEquiv_symm_ideleClass]
  exact QuotientGroup.eq_one_iff x

theorem isQuotientMap_ideleClass :
    let _ : Algebra k K := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    IsQuotientMap (ideleClass d j) := by
  intro alg fld
  exact (ideleEquiv d j).toHomeomorph.isQuotientMap.comp
    (QuotientGroup.isQuotientMap_mk (interiorUnitClasses v))

theorem degree_ideleClass :
    let _ : Algebra k K := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    ∀ x : A, degree d j (ideleClass d j x).toAdd =
      (FunctionField.IdeleClassGroup.degree x).toAdd := by
  intro alg fld x
  rw [ideleClass_wiesend, degree_wiesendEquiv, degree_fromIdeleClass]

theorem reciprocity_ideleClass {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ T) :
    let _ : Algebra k K := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    ∀ [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K] (x : A),
      (reciprocity d j z (ideleClass d j x).toAdd).toMul =
        genericAbelianProjection z (FunctionField.absoluteArtin k K x) := by
  intro alg fld a t ff x
  rw [ideleClass_wiesend, reciprocity_wiesendEquiv, reciprocity_fromIdeleClass]

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
