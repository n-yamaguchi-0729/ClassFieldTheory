/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClassicalCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveArtinNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.MapReciprocity

/-! # The pushforward square for smooth curves and classical idèle classes -/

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

variable (d : Y ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (f : X ⟶ Y) (h : f ≫ d = c)

theorem curveEquiv_mapClasses [LocallyOfFiniteType f] (a : Classes c) :
    curveEquiv d (mapClasses c d f h a) = curvePush c d f h (curveEquiv c a) := by
  apply injective_curveArtin d ηY
  apply Additive.toMul.injective
  rw [curveEquiv_reciprocity, ← curveArtin_push c ηX d f h ηY, curveEquiv_reciprocity,
    reciprocity_mapClasses c d f h ηX ηY]

theorem curveEquiv_push [IsFinite f] (a : Classes c) :
    curveEquiv d (push c d f h a) = curvePush c d f h (curveEquiv c a) := by
  apply injective_curveArtin d ηY
  apply Additive.toMul.injective
  rw [curveEquiv_reciprocity, ← curveArtin_push c ηX d f h ηY, curveEquiv_reciprocity,
    reciprocity_push c d f h ηX ηY]

theorem mapClasses_eq_push_curve [IsFinite f] : mapClasses c d f h = push c d f h := by
  apply AddMonoidHom.ext
  intro a
  apply (curveEquiv d).injective
  rw [curveEquiv_mapClasses, curveEquiv_push]

variable [IsDominant f]

/-- The actual idèle class norm followed by the interior-unit quotient
agrees with pushforward, also when the map of curves is not finite. -/
theorem mapClasses_fromIdeleClass [LocallyOfFiniteType f] :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField d).toAlgebra
    let _ := curveFunctionField c
    let _ := curveFunctionField d
    ∀ a : FunctionField.IdeleClassGroup k L,
      mapClasses c d f h (fromIdeleClass c a).toAdd =
        (fromIdeleClass d (curveFieldNorm c d f h a)).toAdd := by
  intro src tgt cv dv a
  apply (curveEquiv d).injective
  rw [curveEquiv_mapClasses, fromIdeleClass_apply, fromIdeleClass_apply,
    ContinuousAddEquiv.apply_symm_apply, ContinuousAddEquiv.apply_symm_apply,
    curvePush_ideleClass]

/-- In particular this is the finite pushforward defining the norm
subgroup of a connected finite étale cover. -/
theorem push_fromIdeleClass [IsFinite f] :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField d).toAlgebra
    let _ := curveFunctionField c
    let _ := curveFunctionField d
    ∀ a : FunctionField.IdeleClassGroup k L,
      push c d f h (fromIdeleClass c a).toAdd =
        (fromIdeleClass d (curveFieldNorm c d f h a)).toAdd := by
  intro src tgt cv dv a
  rw [← mapClasses_eq_push_curve]
  exact mapClasses_fromIdeleClass c d f h a

end HigherDimensionalClassFieldTheory.Wiesend
