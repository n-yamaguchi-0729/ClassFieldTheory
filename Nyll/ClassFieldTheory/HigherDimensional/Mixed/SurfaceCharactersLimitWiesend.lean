/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersLimit
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianPush

/-! # Finite pushforward and the two Wiesend groups -/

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

theorem modulusLimitPush_fromWiesend (a : Classes pY) :
    modulusLimitPush q p f qY pY ((QY).fromWiesend a) =
      (Q).fromWiesend (push pY p (f ∣_ U) a) := by
  have : T2Space (M).inverseLimit := (M).t2Space_inverseLimit
  have h : modulusLimitPush q p f qY pY ∘ (QY).fromWiesend =
      (Q).fromWiesend ∘ push pY p (f ∣_ U) := by
    refine (cycles_dense pY).equalizer
      ((modulusLimitPush q p f qY pY).continuous.comp (QY).fromWiesend.continuous)
      ((Q).fromWiesend.continuous.comp (continuous_push pY p (f ∣_ U))) ?_
    funext b
    simp only [Function.comp_apply, CycleFamily.fromWiesend_cycles, push_cycles,
      modulusLimitPush_classOf]
  exact congrFun h a

theorem modulusLimitPush_fromHenselian (a : HenselianClasses pY) :
    modulusLimitPush q p f qY pY ((QY).fromHenselian a) =
      (Q).fromHenselian (henselianPush pY p (f ∣_ U) a) := by
  change modulusLimitPush q p f qY pY ((QY).fromWiesend (henselianInclusion pY a)) =
    (Q).fromWiesend (henselianInclusion p _)
  rw [modulusLimitPush_fromWiesend, henselianInclusion_push]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
