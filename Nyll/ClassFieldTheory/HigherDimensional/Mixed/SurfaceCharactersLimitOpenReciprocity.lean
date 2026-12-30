/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersLimitOpenCurve

/-! # Reciprocity for finite morphisms of open schemes

A finite map between regular open schemes need not extend to the chosen
compactifications. The map on each inverse limit still agrees with the map
of abelianized fundamental groups at arbitrary geometric base points.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich
open ProCGroups.Abelian ProCGroups.InverseSystems

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport CurveRestriction

attribute [local instance] open_cycle_jacobson instAddCommGroupAddInverseLimit
attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

variable {X Y : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local notation "M" => (modulusSystem q p)
local notation "Q" => (modulusFamily q p)

open scoped HigherDimensionalClassFieldTheory.KatoSaito.ModulusIndex

variable {V : Y.Opens}
    (qY : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qY]
    (pY : V.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]

local notation "MY" => (modulusSystem qY pY)
local notation "QY" => (modulusFamily qY pY)

variable [JacobsonSpace X] (g : V.toScheme ⟶ U.toScheme) [IsFinite g]
    (hc : (modulusFamily qY pY).Cofinal)

variable [IsIntegral U.toScheme] [IsDominant p]
    [IsIntegral V.toScheme] [IsDominant pY]
    (hU : IsRegular U.toScheme) (hV : IsRegular V.toScheme)

local notation "T" => (curveCohomologySystem q p)
local notation "TY" => (curveCohomologySystem qY pY)
local notation "E" => curveCohomologyStage q p hU
local notation "EY" => curveCohomologyStage qY pY hV
local notation "Z" => curveCohomologyLimitEquiv q p hU
local notation "ZY" => curveCohomologyLimitEquiv qY pY hV

local notation "L" => modulusOpenPush q p qY pY g hc

open AlgebraicGeometry.FiniteEtale
open scoped NumberField

variable {F : Type v} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    {G : Type w} [Field G] [NumberField G] [NumberField.IsTotallyComplex G]
    (e : F →+* U.toScheme.functionField) (eY : G →+* V.toScheme.functionField)
    {Ω Ψ : Type u} [Field Ω] [IsSepClosed Ω] [Field Ψ] [IsSepClosed Ψ]
    (z : Spec (.of Ω) ⟶ U.toScheme) (y : Spec (.of Ψ) ⟶ V.toScheme)

local notation "ρ" => modulusReciprocity q p e hU z
local notation "ρY" => modulusReciprocity qY pY eY hV y

theorem modulusReciprocity_openPush (a : (MY).inverseLimit) :
    abelianFundamentalGroupHom y g z ((ρY) a).toMul =
      ((ρ) ((L) a)).toMul := by
  let φ := abelianFundamentalGroupHom y g z
  have he : (fun b => φ ((ρY) b).toMul) =
      (fun b => ((ρ) ((L) b)).toMul) := by
    refine ((QY).dense_classOf (modulusFamily_surjective qY pY)).equalizer
      (φ.continuous.comp (ρY).continuous)
      ((ρ).continuous.comp (L).continuous) ?_
    funext b
    change φ ((ρY) ((QY).classOf b)).toMul =
      ((ρ) ((L) ((QY).classOf b))).toMul
    rw [modulusOpenPush_classOf, modulusReciprocity_classOf, modulusReciprocity_classOf]
    exact artin_push pY y p z g b
  exact congrFun he a

theorem curveCohomologyReciprocity_openPush (a : (TY).inverseLimit) :
    abelianFundamentalGroupHom y g z ((curveCohomologyReciprocity qY pY eY hV y) a).toMul =
      (curveCohomologyReciprocity q p e hU z
        (curveCohomologyOpenPush q p qY pY g hc hU hV a)).toMul := by
  rw [curveCohomologyReciprocity, curveCohomologyReciprocity, ContinuousAddEquiv.trans_apply,
    ContinuousAddEquiv.trans_apply, curveCohomologyLimitEquiv_openPush]
  exact modulusReciprocity_openPush q p qY pY g hc hU hV e eY z y _

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
