/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersLimitCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersLimitWiesend

/-! # Finite pushforward and the map of abelianized fundamental groups

The Artin comparison on closed points determines the comparison on
the full inverse limits. The homomorphism of abelianized fundamental
groups allows arbitrary geometric base points. -/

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

variable [IsNoetherian X] [JacobsonSpace X] [IsNoetherian Y] [JacobsonSpace Y]
    (f : Y ⟶ X) [IsFinite f]
    (qY : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qY]
    (pY : (f ⁻¹ᵁ U).toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]

local notation "MY" => (modulusSystem qY pY)
local notation "QY" => (modulusFamily qY pY)

local notation "V" => (Modulus U)ᵒᵈ
local notation "P" => pullModulusIndex (U := U) f

variable [IsIntegral U.toScheme] [IsDominant p]
    [IsIntegral (f ⁻¹ᵁ U).toScheme] [IsDominant pY]
    (hU : IsRegular U.toScheme) (hV : IsRegular (f ⁻¹ᵁ U).toScheme)

local notation "T" => (curveCohomologySystem q p)
local notation "TY" => (curveCohomologySystem qY pY)
local notation "E" => curveCohomologyStage q p hU
local notation "EY" => curveCohomologyStage qY pY hV
local notation "Z" => curveCohomologyLimitEquiv q p hU
local notation "ZY" => curveCohomologyLimitEquiv qY pY hV

open AlgebraicGeometry.FiniteEtale
open scoped NumberField HigherDimensionalClassFieldTheory.KatoSaito.ModulusIndex

variable {F : Type v} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    {G : Type w} [Field G] [NumberField G] [NumberField.IsTotallyComplex G]
    (e : F →+* U.toScheme.functionField) (eY : G →+* (f ⁻¹ᵁ U).toScheme.functionField)
    {Ω Ψ : Type u} [Field Ω] [IsSepClosed Ω] [Field Ψ] [IsSepClosed Ψ]
    (z : Spec (.of Ω) ⟶ U.toScheme) (y : Spec (.of Ψ) ⟶ (f ⁻¹ᵁ U).toScheme)

local notation "ρ" => modulusReciprocity q p e hU z
local notation "ρY" => modulusReciprocity qY pY eY hV y

theorem modulusReciprocity_push (a : (MY).inverseLimit) :
    abelianFundamentalGroupHom y (f ∣_ U) z ((ρY) a).toMul =
      ((ρ) (modulusLimitPush q p f qY pY a)).toMul := by
  let φ := abelianFundamentalGroupHom y (f ∣_ U) z
  have he : (fun b => φ ((ρY) b).toMul) =
      (fun b => ((ρ) (modulusLimitPush q p f qY pY b)).toMul) := by
    refine ((QY).dense_classOf (modulusFamily_surjective qY pY)).equalizer
      (φ.continuous.comp (ρY).continuous)
      ((ρ).continuous.comp (modulusLimitPush q p f qY pY).continuous) ?_
    funext b
    change φ ((ρY) ((QY).classOf b)).toMul =
      ((ρ) (modulusLimitPush q p f qY pY ((QY).classOf b))).toMul
    rw [modulusLimitPush_classOf, modulusReciprocity_classOf, modulusReciprocity_classOf]
    exact artin_push pY y p z (f ∣_ U) b
  exact congrFun he a

theorem curveCohomologyReciprocity_push (a : (TY).inverseLimit) :
    abelianFundamentalGroupHom y (f ∣_ U) z ((curveCohomologyReciprocity qY pY eY hV y) a).toMul =
      (curveCohomologyReciprocity q p e hU z
        (curveCohomologyLimitPush q p f qY pY hU hV a)).toMul := by
  rw [curveCohomologyReciprocity, curveCohomologyReciprocity, ContinuousAddEquiv.trans_apply,
    ContinuousAddEquiv.trans_apply, curveCohomologyLimitEquiv_push]
  exact modulusReciprocity_push q p f qY pY hU hV e eY z y _

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
