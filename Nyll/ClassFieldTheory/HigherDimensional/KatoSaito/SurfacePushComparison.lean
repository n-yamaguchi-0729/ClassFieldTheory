/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfacePush
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceProjection
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceCurveEquiv
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersLimitOpenCurve

/-! # Naturality in the two curve presentations of a surface class group -/

@[expose] public section

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

open Wiesend.Mixed MilnorSupport

variable {X : Scheme.{u}} {U : X.Opens} [IsIntegral X]
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (hd : topologicalKrullDim X = 2)
    [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    (hU : IsRegular U.toScheme)

local notation "e" => pointDegree q hd hU

open AlgebraicGeometry.FiniteEtale
open scoped HigherDimensionalClassFieldTheory.KatoSaito.ModulusIndex

open Topology ProCGroups.InverseSystems
attribute [local instance] instAddCommGroupAddInverseLimit open_cycle_jacobson

variable {Y : Scheme.{u}} {V : Y.Opens} [IsIntegral Y]
    (qY : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qY]
    (pY : V.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]
    (hdY : topologicalKrullDim Y = 2)
    [IsNoetherian Y] [IsNormal Y] [JacobsonSpace Y]
    (hV : IsRegular V.toScheme)
    (f : V.toScheme ⟶ U.toScheme) [IsFinite f]
    [IsIntegral V.toScheme] [IsDominant pY]
    (hB : HasCommonAffine Y)
    {G : Type w} [Field G] [NumberField G] [NumberField.IsTotallyComplex G]
    (ιY : G →+* V.toScheme.functionField)


local notation "P" => push q p hd hU qY pY hdY hV f hB ιY
variable [IsIntegral U.toScheme] [IsDominant p] (hA : HasCommonAffine X)

local notation "S" => modulusSystem q p
local notation "SY" => modulusSystem qY pY
local notation "T" => curveCohomologySystem q p
local notation "TY" => curveCohomologySystem qY pY
local notation "cm" => modulusFamily_cofinal qY pY ιY hV
local notation "m" => modulusOpenPush q p qY pY f cm
local notation "c" => curveCohomologyOpenPush q p qY pY f cm hU hV

theorem toCommon_push (a : classGroup V 2) :
    toCommon q p hd hU hA ((P) a) = (m) (toCommon qY pY hdY hV hB a) := by
  have : T2Space (S).inverseLimit := (S).t2Space_inverseLimit
  have he : toCommon q p hd hU hA ∘ (P) = (m) ∘ toCommon qY pY hdY hV hB := by
    refine (dense_cycle qY pY hdY hV).equalizer
      ((toCommon q p hd hU hA).continuous.comp (P).continuous)
      ((m).continuous.comp (toCommon qY pY hdY hV hB).continuous) ?_
    funext b
    simp only [Function.comp_apply, push_cycle, toCommon_cycle, modulusOpenPush_classOf]
  exact congrFun he a

variable {F : Type v} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (ι : F →+* U.toScheme.functionField)

theorem push_commonEquiv (a : (SY).inverseLimit) :
    (P) (commonEquiv qY pY hdY hV hB ιY a) = commonEquiv q p hd hU hA ι ((m) a) := by
  apply (commonEquiv q p hd hU hA ι).symm.injective
  rw [ContinuousAddEquiv.symm_apply_apply, commonEquiv_symm, toCommon_push,
    ← commonEquiv_symm qY pY hdY hV hB ιY, ContinuousAddEquiv.symm_apply_apply]

theorem push_curveEquiv (a : (TY).inverseLimit) :
    (P) (curveEquiv qY pY hdY hV hB ιY a) = curveEquiv q p hd hU hA ι ((c) a) := by
  rw [curveEquiv, ContinuousAddEquiv.trans_apply, curveEquiv, ContinuousAddEquiv.trans_apply,
    curveCohomologyLimitEquiv_openPush, push_commonEquiv q p hd hU qY pY hdY hV f hB ιY hA ι]

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
