/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianQuotient
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveDensity

/-! # Henselian curve summands for the Wiesend presentation -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicCurve FunctionField.RayClass
open EtaleFundamentalGroups.Inertia

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {T : Scheme.{u}} (c : T ⟶ Spec (.of k))
    [IsCurve k c] [SmoothOfRelativeDimension 1 c]

local notation "F" => T.functionField
local notation "v" => closedPointPlace c

/-- The idèle classes with henselian boundary components, with the topology
induced from the full open-curve class group. -/
def henselianCurveClasses : AddSubgroup (CurveClasses c) :=
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  (henselianOpenCurveClasses v).toAddSubgroup

omit [Finite k] in
theorem curvePoint_mem_henselianCurveClasses (x : closedPoints T) :
    curvePoint c x ∈ henselianCurveClasses c := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  exact openCurvePoint_mem_henselian v x

omit [Finite k] in
theorem curveCycles_mem_henselianCurveClasses (d : ZeroCycle T) :
    curveCycles c d ∈ henselianCurveClasses c := by
  rw [curveCycles, ZeroCycle.lift_apply]
  exact AddSubgroup.sum_mem _ fun x _ =>
    (henselianCurveClasses c).zsmul_mem (curvePoint_mem_henselianCurveClasses c x) (d x)

/-- Closed points already generate a dense subgroup of the full group. -/
theorem dense_henselianCurveClasses : Dense (henselianCurveClasses c : Set (CurveClasses c)) := by
  refine Dense.mono ?_ (curveCycles_dense c)
  rintro _ ⟨d, rfl⟩
  exact curveCycles_mem_henselianCurveClasses c d

end HigherDimensionalClassFieldTheory.Wiesend
