/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveNormImage
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRay
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianRayImage
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Extension.OnePlaceNorm

/-! # A local norm criterion for a curve modulus

For a finite étale cover, choose a single place above each omitted
place at which the prescribed higher units are local norms. Inserting
these norms as one-place idèles proves the full ray subgroup lies in
the norm image. The same conclusion holds on henselian curve classes. -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicCurve
open EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (d : Y ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (f : X ⟶ Y) [IsFiniteEtale f] (h : f ≫ d = c) (m : CurveModulus d)

local notation "L" => X.functionField
local notation "K" => Y.functionField
local notation "w" => closedPointPlace d

/-- At each omitted place, the local units of the prescribed depth
are norms from one of the places of the cover above it. -/
def curveBoundaryLocalNorm : Prop :=
  let _ : Surjective f := IsFiniteEtale.surjective f
  let _ : IsDominant f := ⟨f.surjective.denseRange⟩
  let _ : Algebra k L := (baseToFunctionField c).toAlgebra
  let _ : Algebra k K := (baseToFunctionField d).toAlgebra
  let _ : Algebra K L := (f.denseFieldMap f.denseRange).toAlgebra
  let _ := curveFieldTower c d f h
  let _ := finite_curveField c d f h
  ∀ P : Place k K, P ∉ Set.range w → ∃ Q : Place k L, ∃ hQ : Q.restrict K = P,
    localHigherUnitGroup P (m P) ≤ (FunctionField.IdeleGroup.localNormOver P Q hQ).range

/-- The local norm condition implies inclusion of the prescribed full
ray subgroup in the pushforward image. -/
theorem curveRayUnits_le_curvePush_range_of_localNorm (hN : curveBoundaryLocalNorm c d f h m) :
    curveRayUnits d m ≤ (curvePush c d f h).range := by
  have : Surjective f := IsFiniteEtale.surjective f
  have : IsDominant f := ⟨f.surjective.denseRange⟩
  let _ : Algebra k L := (baseToFunctionField c).toAlgebra
  let _ : Algebra k K := (baseToFunctionField d).toAlgebra
  let _ := curveFunctionField c
  let _ := curveFunctionField d
  let _ : Algebra K L := (f.denseFieldMap f.denseRange).toAlgebra
  have : IsScalarTower k K L := curveFieldTower c d f h
  have : FiniteDimensional K L := finite_curveField c d f h
  have := essFiniteType_functionField d
  obtain ⟨a, t, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k K)
  let B := (Subgroup.toAddSubgroup (G := OpenCurveClasses w)).symm (curvePush c d f h).range
  have ho : IsOpen (B : Set (OpenCurveClasses w)) := isOpen_curvePush_range c d f h
  change boundaryUnits w m ≤ B
  apply (boundaryUnits_le_iff_localHigherUnitGroup w m B ho).mpr
  intro P hP x hx
  obtain ⟨Q, hQ, hn⟩ := hN P hP
  subst P
  obtain ⟨y, hy⟩ := hn hx
  change FunctionField.IdeleGroup.localNorm («K» := K) Q y = x at hy
  let b := FunctionField.IdeleClassGroup.mk (FunctionField.IdeleGroup.placeIdele Q y)
  change Additive.ofMul (openCurveLocal w (Q.restrict K) x) ∈ (curvePush c d f h).range
  refine ⟨(curveIdeleClass c b).toAdd, ?_⟩
  erw [curvePush_ideleClass]
  have he : curveFieldNorm c d f h b =
      FunctionField.IdeleClassGroup.mk (FunctionField.IdeleGroup.placeIdele (Q.restrict K)
        (FunctionField.IdeleGroup.localNorm («K» := K) Q y)) :=
    (FunctionField.IdeleClassGroup.normOfTrdegEqOne_mk (IsCurveOver.trdeg_eq_one k K)
      (FunctionField.IdeleGroup.placeIdele Q y)).trans
      (congrArg FunctionField.IdeleClassGroup.mk (FunctionField.IdeleGroup.norm_placeIdele Q y))
  rw [he, hy]
  rfl

/-- The same local condition on the completed fields suffices to obtain
actual henselian lifts of all henselian ray classes. -/
theorem henselianCurveRayUnits_le_henselianCurvePush_range_of_localNorm
    (hN : curveBoundaryLocalNorm c d f h m) :
    henselianCurveRayUnits d m ≤ (henselianCurvePush c d f h).toAddMonoidHom.range := by
  rw [← comap_curvePush_range c d f h]
  exact AddSubgroup.comap_mono (curveRayUnits_le_curvePush_range_of_localNorm c d f h m hN)

end HigherDimensionalClassFieldTheory.Wiesend
