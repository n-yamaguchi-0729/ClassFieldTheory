/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveFieldNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveComparison

/-! # Passing between Wiesend classes and classical global idèle classes

The invertible comparison uses the quotient by the interior units.
The missing places retain their full multiplicative groups.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve LocalClassFieldTheory ProCGroups.Abelian
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

local notation "L" => X.functionField
local notation "K" => Y.functionField
local notation "ηX" => X.genericExtensionMorphism (SeparableClosure X.functionField)
local notation "ηY" => Y.genericExtensionMorphism (SeparableClosure Y.functionField)

local notation "v" => closedPointPlace c
local notation "I" => FunctionField.IdeleClassGroup k L

/-- The topological group isomorphism from the classical multiplicative
presentation modulo interior units to the Wiesend group. -/
def ideleEquiv :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    OpenCurveClasses v ≃ₜ* Multiplicative (Classes c) := by
  intro base cv
  let e := (curveEquiv c).symm
  exact
    { toMulEquiv := e.toAddEquiv.toMultiplicative
      continuous_toFun := e.continuous
      continuous_invFun := e.symm.continuous }

/-- Global idèle classes map continuously onto Wiesend classes. -/
def fromIdeleClass :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    I →ₜ* Multiplicative (Classes c) := by
  intro base cv
  exact
    { toMonoidHom := (ideleEquiv c).toMulEquiv.toMonoidHom.comp (toOpenCurveClasses v)
      continuous_toFun := (ideleEquiv c).continuous.comp QuotientGroup.continuous_mk }

theorem fromIdeleClass_apply :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    ∀ a : I, (fromIdeleClass c a).toAdd =
      (curveEquiv c).symm (curveIdeleClass c a).toAdd := by
  intro base cv a
  rfl

@[simp]
theorem ideleEquiv_symm_fromIdeleClass :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    ∀ a : I, (ideleEquiv c).symm (fromIdeleClass c a) = toOpenCurveClasses v a := by
  intro base cv a
  exact (ideleEquiv c).symm_apply_apply (toOpenCurveClasses v a)

theorem surjective_fromIdeleClass :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    Function.Surjective (fromIdeleClass c) := by
  intro base cv
  exact (ideleEquiv c).surjective.comp (QuotientGroup.mk'_surjective _)

theorem isOpenMap_fromIdeleClass :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    IsOpenMap (fromIdeleClass c) := by
  intro base cv
  exact (ideleEquiv c).toHomeomorph.isOpenMap.comp QuotientGroup.isOpenMap_coe

theorem fromIdeleClass_ker :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    (fromIdeleClass c).toMonoidHom.ker = interiorUnitClasses v := by
  intro base cv
  ext a
  change fromIdeleClass c a = 1 ↔ _
  rw [← (ideleEquiv c).symm.injective.eq_iff, map_one, ideleEquiv_symm_fromIdeleClass]
  exact QuotientGroup.eq_one_iff a

theorem degree_fromIdeleClass :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    ∀ a : I, degree c (fromIdeleClass c a).toAdd =
      (FunctionField.IdeleClassGroup.degree a).toAdd := by
  intro base cv a
  rw [← curveEquiv_degree, fromIdeleClass_apply, ContinuousAddEquiv.apply_symm_apply]
  rfl

/-- The original global Artin map, followed by the projection to the
curve fundamental group, is precisely Wiesend reciprocity. -/
theorem reciprocity_fromIdeleClass {E : Type u} [Field E] [IsSepClosed E] (z : Spec (.of E) ⟶ X) :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    ∀ [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L] (a : I),
      (reciprocity c z (fromIdeleClass c a).toAdd).toMul =
        genericAbelianProjection z (FunctionField.absoluteArtin k L a) := by
  intro base cv alg tower ff a
  rw [← curveEquiv_reciprocity, fromIdeleClass_apply, ContinuousAddEquiv.apply_symm_apply]
  nyll_kernel_exact curveArtin_ideleClass c z a

end HigherDimensionalClassFieldTheory.Wiesend
