/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveClasses
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ReducedBoundary
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
import Nyll.SchemeTheory.Morphisms.SmoothCurveCompletion

/-! # Boundary units and the tame subgroup of a smooth curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicCurve
open EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {X C : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

local notation "F" => X.functionField
local notation "v" => closedPointPlace c

/-- A reduced modulus with support exactly the missing places. -/
theorem exists_reduced_boundary :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    ∃ m : FunctionField.RayClass.Modulus k F, (∀ w, m w ≤ 1) ∧
      ∀ w, m w = 0 ↔ w ∈ Set.range v := by
  obtain ⟨C, d, j, _, _, _, _, rfl, _⟩ := exists_smooth_curve_completion c
  intro base
  refine ⟨openSourceBoundaryModulus d j, openSourceBoundaryModulus_le_one d j, fun w => ?_⟩
  rw [openSourceBoundaryModulus_eq_zero_iff]
  refine ⟨exists_closedPointPlace_of_not_mem_openSourceBoundary d j w, ?_⟩
  rintro ⟨x, rfl⟩
  exact closedPointPlace_not_mem_openSourceBoundary d j x

/-- The reduced modulus is intrinsic to the curve. -/
def reducedBoundary :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    FunctionField.RayClass.Modulus k F := (exists_reduced_boundary c).choose

theorem reducedBoundary_spec :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    (∀ w, reducedBoundary c w ≤ 1) ∧
      ∀ w, reducedBoundary c w = 0 ↔ w ∈ Set.range v :=
  (exists_reduced_boundary c).choose_spec

theorem reducedBoundary_eq (d : C ⟶ Spec (.of k)) [IsIntegral C] [IsProper d]
    [SmoothOfRelativeDimension 1 d] (j : X ⟶ C) [IsOpenImmersion j]
    [IsCurve k (j ≫ d)] [SmoothOfRelativeDimension 1 (j ≫ d)] :
    reducedBoundary (j ≫ d) = openSourceBoundaryModulus d j := by
  let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
  ext w
  have ha := (reducedBoundary_spec (j ≫ d)).1 w
  have hb := openSourceBoundaryModulus_le_one d j w
  have he : reducedBoundary (j ≫ d) w = 0 ↔ openSourceBoundaryModulus d j w = 0 := by
    rw [(reducedBoundary_spec (j ≫ d)).2, openSourceBoundaryModulus_eq_zero_iff]
    refine ⟨?_, exists_closedPointPlace_of_not_mem_openSourceBoundary d j w⟩
    rintro ⟨x, rfl⟩
    exact closedPointPlace_not_mem_openSourceBoundary d j x
  omega

omit [Finite k] in
/-- Ordinary local units at infinity, with their relations in the curve group. -/
def curveUnits : AddSubgroup (CurveClasses c) :=
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  (Subgroup.toAddSubgroup (G := OpenCurveClasses v)) (boundaryUnits v 0)

/-- Principal local units at infinity, with the actual reduced boundary. -/
def curveWild : AddSubgroup (CurveClasses c) :=
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  (Subgroup.toAddSubgroup (G := OpenCurveClasses v)) (boundaryUnits v (reducedBoundary c))

theorem curveWild_le_curveUnits : curveWild c ≤ curveUnits c := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  exact Subgroup.toAddSubgroup.monotone (boundaryUnits_le_zero v (reducedBoundary c))

omit [Finite k] in
theorem curveUnits_le_ker : curveUnits c ≤ (curveDegree c).ker := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  exact fun _ ha => boundaryUnits_le_baseDegree_ker v 0 ha

theorem isOpen_curveWild : IsOpen (curveWild c : Set (CurveClasses c)) := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  have := essFiniteType_functionField c
  obtain ⟨a, t, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  exact isOpen_boundaryUnits v (reducedBoundary c)

/-- The intrinsic prime-to-characteristic criterion for a discrete quotient. -/
theorem curveWild_le_iff (H : AddSubgroup (CurveClasses c))
    (ho : IsOpen (H : Set (CurveClasses c))) :
    curveWild c ≤ H ↔
      ∀ a ∈ curveUnits c, ∃ n : ℕ, n.Coprime (ringChar k) ∧ n • a ∈ H := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  have := essFiniteType_functionField c
  obtain ⟨a, t, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  let B : Subgroup (OpenCurveClasses v) := (Subgroup.toAddSubgroup (G := OpenCurveClasses v)).symm H
  exact reduced_boundaryUnits_le_iff v (reducedBoundary c) (reducedBoundary_spec c).1
    (fun w => ((reducedBoundary_spec c).2 w).mp) B ho

end HigherDimensionalClassFieldTheory.Wiesend
