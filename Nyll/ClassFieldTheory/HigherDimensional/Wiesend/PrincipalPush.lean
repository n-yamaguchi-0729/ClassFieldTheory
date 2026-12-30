/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.LocalPrincipal
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveArtinNorm
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.PrincipalNorm
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Extension.OnePlaceNorm
public import Nyll.EtaleFundamentalGroups.Inertia.PartialPlaceRestriction

/-! # Principal units under pushforward between smooth curves -/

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

local notation "v" => closedPointPlace c
local notation "w" => closedPointPlace d

/-- The single-place principal subgroup maps into the principal subgroup
of the actual restriction of that place. -/
theorem curvePush_principalImage [LocallyOfFiniteType f] :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField d).toAlgebra
    let _ := curveFunctionField c
    let _ := curveFunctionField d
    let _ : Algebra K L := (f.denseFieldMap f.denseRange).toAlgebra
    let _ := curveFieldTower c d f h
    let _ := finite_curveField c d f h
    ∀ Q : Place k L, (Subgroup.toAddSubgroup (G := OpenCurveClasses v)) (principalImage v Q) ≤
      ((Subgroup.toAddSubgroup (G := OpenCurveClasses w)) (principalImage w (Q.restrict K))).comap
        (curvePush c d f h) := by
  intro src tgt cv dv ext tower fin Q
  have := essFiniteType_functionField d
  obtain ⟨a, t, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k K)
  intro b hb
  change b.toMul ∈ principalImage v Q at hb
  obtain ⟨x, hx, hx'⟩ := hb
  have he : (curveIdeleClass c
      (FunctionField.IdeleClassGroup.mk (FunctionField.IdeleGroup.placeIdele Q x))).toAdd = b :=
    congrArg Additive.ofMul hx'
  change (curvePush c d f h b).toMul ∈ principalImage w (Q.restrict K)
  erw [← he, curvePush_ideleClass]
  have hn : curveFieldNorm c d f h
      (FunctionField.IdeleClassGroup.mk (FunctionField.IdeleGroup.placeIdele Q x)) =
      FunctionField.IdeleClassGroup.mk (FunctionField.IdeleGroup.placeIdele (Q.restrict K)
        (FunctionField.IdeleGroup.localNorm («K» := K) Q x)) := by
    exact (FunctionField.IdeleClassGroup.normOfTrdegEqOne_mk (IsCurveOver.trdeg_eq_one k K)
      (FunctionField.IdeleGroup.placeIdele Q x)).trans
      (congrArg FunctionField.IdeleClassGroup.mk (FunctionField.IdeleGroup.norm_placeIdele Q x))
  rw [hn]
  exact ⟨_, localNorm_mem_principal Q x hx, rfl⟩

end HigherDimensionalClassFieldTheory.Wiesend
