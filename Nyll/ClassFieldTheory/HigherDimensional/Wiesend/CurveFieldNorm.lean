/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GenericArtin
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.AbsoluteArtinNorm
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Extension.IntrinsicNorm
public import Nyll.SchemeTheory.FunctionFields.StructureMorphismNaturality
public import Nyll.SchemeTheory.FunctionFields.GenericPointNaturality

/-! # Norms of the original function fields of smooth curves -/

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

/-- Image of an actual global idèle class on the smooth open curve.
No modulus or rational parameter enters the definition. -/
def curveIdeleClass :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    FunctionField.IdeleClassGroup k L →* Multiplicative (CurveClasses c) := by
  intro base cv
  exact (toOpenCurveClasses (closedPointPlace c)).toAdditive.toMultiplicativeRight

variable (d : Y ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (f : X ⟶ Y) [IsDominant f] (h : f ≫ d = c)

include h in
omit [Finite k] [SmoothOfRelativeDimension 1 c]
  [SmoothOfRelativeDimension 1 d] in
theorem curveFieldTower :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField d).toAlgebra
    let _ : Algebra K L := (f.denseFieldMap f.denseRange).toAlgebra
    IsScalarTower k K L := by
  intro src tgt ext
  apply IsScalarTower.of_algebraMap_eq'
  exact (congrArg (baseToFunctionField) h).symm.trans
    (functionFieldMap_comp_baseToFunctionField d f f.denseRange).symm

private theorem finite_extension {F E : Type u} [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    [IsCurveOver k F] [IsCurveOver k E]
    [Algebra.EssFiniteType k F] [Algebra.EssFiniteType k E] :
    FiniteDimensional F E := by
  have he := trdeg_add_eq k F (A := E)
  rw [IsCurveOver.trdeg_eq_one k F, IsCurveOver.trdeg_eq_one k E] at he
  have : Algebra.IsAlgebraic F E := by
    apply trdeg_eq_zero_iff.mp
    apply le_antisymm _ zero_le
    apply Cardinal.add_one_le_add_one_iff.mp
    rw [zero_add, add_comm, he]
  have := Algebra.EssFiniteType.of_comp k F E
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

include h in
theorem finite_curveField :
    let _ : Algebra K L := (f.denseFieldMap f.denseRange).toAlgebra
    FiniteDimensional K L := by
  intro ext
  let _ : Algebra k L := (baseToFunctionField c).toAlgebra
  let _ : Algebra k K := (baseToFunctionField d).toAlgebra
  have := curveFieldTower c d f h
  have := curveFunctionField c
  have := curveFunctionField d
  have := essFiniteType_functionField c
  have := essFiniteType_functionField d
  exact finite_extension (k := k)

/-- The classical idèle class norm along the given dominant morphism of
smooth curves, including a possibly inseparable part. -/
def curveFieldNorm (h : f ≫ d = c) :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField d).toAlgebra
    let _ := curveFunctionField c
    let _ := curveFunctionField d
    FunctionField.IdeleClassGroup k L →* FunctionField.IdeleClassGroup k K := by
  intro src tgt cv dv
  let _ : Algebra K L := (f.denseFieldMap f.denseRange).toAlgebra
  have := curveFieldTower c d f h
  have := finite_curveField c d f h
  have := essFiniteType_functionField d
  exact FunctionField.IdeleClassGroup.normOfTrdegEqOne (IsCurveOver.trdeg_eq_one k K)

end HigherDimensionalClassFieldTheory.Wiesend
