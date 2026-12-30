/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClassicalNorm
public import Nyll.ProCGroups.Abelian.QuotientPresentation

/-! # The classical norm quotient for a finite map of smooth curves -/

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

variable (d : Y ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (f : X ⟶ Y) [IsDominant f] (h : f ≫ d = c)

variable [IsFinite f]

/-- The classical idèle class norm group maps onto the Wiesend norm group. -/
theorem fieldNorm_range :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField d).toAlgebra
    let _ := curveFunctionField c
    let _ := curveFunctionField d
    (curveFieldNorm c d f h).range.map (fromIdeleClass d).toMonoidHom =
      (push c d f h).range.toSubgroup := by
  intro src tgt cv dv
  ext b
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, push_fromIdeleClass c d f h a⟩
  · rintro ⟨a, he⟩
    obtain ⟨x, hx⟩ := surjective_fromIdeleClass c (Multiplicative.ofAdd a)
    refine ⟨_, ⟨x, rfl⟩, Multiplicative.toAdd.injective ?_⟩
    change (fromIdeleClass d (curveFieldNorm c d f h x)).toAdd = b.toAdd
    rw [← push_fromIdeleClass, hx]
    exact he

/-- A global idèle class is a norm on the open curve up to the local
units at its interior places. -/
theorem comap_fieldNorm :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField d).toAlgebra
    let _ := curveFunctionField c
    let _ := curveFunctionField d
    let _ := FunctionField.IdeleClassGroup.commGroup k K
    (push c d f h).range.toSubgroup.comap (fromIdeleClass d).toMonoidHom =
      (curveFieldNorm c d f h).range ⊔ interiorUnitClasses (closedPointPlace d) := by
  intro src tgt cv dv comm
  exact comap_of_presentation _ _ _ _ (fromIdeleClass_ker d) (fieldNorm_range c d f h)

/-- Change presentations in either direction on the actual norm
quotient. No conductor bound or abelian hypothesis is necessary. -/
def classicalNormEquiv :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField d).toAlgebra
    let _ := curveFunctionField c
    let _ := curveFunctionField d
    let _ := FunctionField.IdeleClassGroup.commGroup k K
    (FunctionField.IdeleClassGroup k K ⧸
      ((curveFieldNorm c d f h).range ⊔ interiorUnitClasses (closedPointPlace d))) ≃*
        Multiplicative (Classes d ⧸ (push c d f h).range) := by
  intro src tgt cv dv comm
  exact quotientPresentation _ _ _ _ (surjective_fromIdeleClass d)
    (fromIdeleClass_ker d) (fieldNorm_range c d f h)

@[simp]
theorem classicalNormEquiv_mk :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField d).toAlgebra
    let _ := curveFunctionField c
    let _ := curveFunctionField d
    let _ := FunctionField.IdeleClassGroup.commGroup k K
    ∀ a : FunctionField.IdeleClassGroup k K,
      (classicalNormEquiv c d f h (QuotientGroup.mk a)).toAdd =
        QuotientAddGroup.mk (fromIdeleClass d a).toAdd := by
  intro src tgt cv dv comm a
  rfl

theorem classicalNormEquiv_symm_mk :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField d).toAlgebra
    let _ := curveFunctionField c
    let _ := curveFunctionField d
    let _ := FunctionField.IdeleClassGroup.commGroup k K
    ∀ a : FunctionField.IdeleClassGroup k K,
      (classicalNormEquiv c d f h).symm
        (Multiplicative.ofAdd (QuotientAddGroup.mk (fromIdeleClass d a).toAdd)) =
          QuotientGroup.mk a := by
  intro src tgt cv dv comm a
  exact (classicalNormEquiv c d f h).symm_apply_apply (QuotientGroup.mk a)

end HigherDimensionalClassFieldTheory.Wiesend
