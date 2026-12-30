/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveIdeles
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurvePush
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClassicalChow

/-! # The cohomological and zero-cycle presentations on a proper curve -/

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

variable [IsProper (j ≫ d)]

/-- In the proper case the cohomological class group recovers the full Chow group. -/
def chowEquiv : classGroup V 1 ≃+ ChowZero c :=
  (wiesendEquiv d j).symm.toAddEquiv.trans (properEquiv c)

theorem chowEquiv_wiesendEquiv (x : Wiesend.Classes c) :
    chowEquiv d j (wiesendEquiv d j x) = properEquiv c x :=
  congrArg (properEquiv c) ((wiesendEquiv d j).symm_apply_apply x)

theorem chowEquiv_cycle (a : ZeroCycle T) :
    chowEquiv d j (cycle d j a) = ChowZero.classOf c a := by
  rw [← wiesendEquiv_cycles, chowEquiv_wiesendEquiv, properEquiv_cycles]

theorem chowEquiv_symm_classOf (a : ZeroCycle T) :
    (chowEquiv d j).symm (ChowZero.classOf c a) = cycle d j a :=
  (chowEquiv d j).symm_apply_eq.mpr (chowEquiv_cycle d j a).symm

theorem degree_chowEquiv (x : classGroup V 1) :
    ChowZero.degree c (chowEquiv d j x) = degree d j x := by
  obtain ⟨a, rfl⟩ := (wiesendEquiv d j).surjective x
  rw [chowEquiv_wiesendEquiv, properEquiv_degree, degree_wiesendEquiv]

theorem reciprocity_chowEquiv {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ T) (x : classGroup V 1) :
    HigherDimensionalClassFieldTheory.reciprocity c z (chowEquiv d j x) = reciprocity d j z x := by
  obtain ⟨a, rfl⟩ := (wiesendEquiv d j).surjective x
  rw [chowEquiv_wiesendEquiv, properEquiv_reciprocity, reciprocity_wiesendEquiv]

theorem chowEquiv_ideleClass :
    let _ : Algebra k K := (baseToFunctionField c).toAlgebra
    let _ := curveFunctionField c
    ∀ x : A, chowEquiv d j (ideleClass d j x).toAdd =
      (ideleChowEquiv c (toOpenCurveClasses v x)).toAdd := by
  intro alg fld x
  rw [ideleClass_wiesend, chowEquiv_wiesendEquiv, ideleChowEquiv_apply]

variable {E Y : Scheme.{u}} [IsIntegral E] [IsIntegral Y]
    (e : E ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 e] [IsProper e]
    (i : Y ⟶ E) [IsOpenImmersion i] [IsCurve k (i ≫ e)]
    [SmoothOfRelativeDimension 1 (i ≫ e)] [IsProper (i ≫ e)]
    (f : T ⟶ Y) [IsProper f] (h : f ≫ i ≫ e = j ≫ d)

theorem chowEquiv_push (x : classGroup V 1) :
    chowEquiv e i (push d j e i f h x) =
      ChowZero.push c (i ≫ e) f h (chowEquiv d j x) := by
  obtain ⟨a, rfl⟩ := (wiesendEquiv d j).surjective x
  rw [push_wiesendEquiv, chowEquiv_wiesendEquiv, chowEquiv_wiesendEquiv, properEquiv_mapClasses]

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
