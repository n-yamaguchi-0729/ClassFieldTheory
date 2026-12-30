/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveFieldNorm
public import Nyll.EtaleFundamentalGroups.GeometricFiber.SeparableSourceMap

/-! # Classical field norms compute the pushforward on all curve classes -/

public section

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

/-- For the generic base point the canonical projection from the absolute
abelian Galois group is the actual map of the geometric generic point. -/
theorem genericAbelianProjection_at_generic [IsIntegral X]
    (a : localAbsoluteAbelianProfinite L) :
    genericAbelianProjection ηX a = TopologicalAbelianization.map
      (fieldSourceAbsoluteGaloisHom L (SeparableClosure L) (X.fromSpecStalk (genericPoint X)))
      a := by
  obtain ⟨σ, rfl⟩ := TopologicalAbelianization.surjective_mk _ a
  exact (genericAbelianProjection_mk σ).trans (TopologicalAbelianization.map_apply_mk _ _).symm

theorem curveArtin_curveIdeleClass {E : Type u} [Field E] [IsSepClosed E] (z : Spec (.of E) ⟶ X) :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    ∀ [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]
      (a : FunctionField.IdeleClassGroup k L),
      (curveArtin c z (curveIdeleClass c a).toAdd).toMul =
        genericAbelianProjection z (FunctionField.absoluteArtin k L a) := by
  intro base cv alg tower ff a
  nyll_kernel_exact curveArtin_ideleClass c z a

variable (d : Y ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (f : X ⟶ Y) [IsDominant f] (h : f ≫ d = c)

theorem genericAbelianProjection_naturality [IsIntegral X] [IsIntegral Y]
    (a : localAbsoluteAbelianProfinite L) :
    abelianFundamentalGroupHom ηX f ηY (genericAbelianProjection ηX a) =
      genericAbelianProjection ηY (FunctionField.nativeAbsoluteAbelianMap
        (f.denseFieldMap f.denseRange) a) := by
  rw [genericAbelianProjection_at_generic, genericAbelianProjection_at_generic]
  exact nativeSourceAbelianMap_naturality f _ _ _ (Spec_functionFieldMap_fromSpecStalk f _) a

/-- Norm compatibility on every idèle class, before completion, with
the classical norm including its inseparable part. -/
theorem curvePush_ideleClass [LocallyOfFiniteType f] :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField d).toAlgebra
    let _ := curveFunctionField c
    let _ := curveFunctionField d
    ∀ a : FunctionField.IdeleClassGroup k L,
      curvePush c d f h (curveIdeleClass c a).toAdd =
        (curveIdeleClass d (curveFieldNorm c d f h a)).toAdd := by
  intro src tgt cv dv a
  let _ : Algebra K L := (f.denseFieldMap f.denseRange).toAlgebra
  have := curveFieldTower c d f h
  have := finite_curveField c d f h
  have := essFiniteType_functionField c
  have := essFiniteType_functionField d
  obtain ⟨aK, tK, ffK⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k K)
  obtain ⟨aL, tL, ffL⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k L)
  apply injective_curveArtin d ηY
  apply Additive.toMul.injective
  rw [← curveArtin_push c ηX d f h ηY, curveArtin_curveIdeleClass, curveArtin_curveIdeleClass,
    genericAbelianProjection_naturality]
  nyll_kernel_exact congrArg (genericAbelianProjection ηY)
    (FunctionField.absoluteArtin_finiteNorm k K L a)

end HigherDimensionalClassFieldTheory.Wiesend
