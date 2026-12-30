/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersChange
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CycleExtension
public import Nyll.ProCGroups.InverseSystems.AdditiveStageMaps

/-! # Pushforward between the inverse limits of modulus quotients -/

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

section Index

variable (f : Y ⟶ X)

/-- Pullback on the indexing sets ordered by increasing precision. -/
def pullModulusIndex (i : (Modulus U)ᵒᵈ) : (Modulus (f ⁻¹ᵁ U))ᵒᵈ :=
  OrderDual.toDual (pullModulus f (OrderDual.ofDual i))

theorem pullModulusIndex_mono : Monotone (pullModulusIndex (U := U) f) :=
  fun i j h => pullModulus_mono f (show OrderDual.ofDual j ≤ OrderDual.ofDual i from h)

end Index

variable [IsNoetherian X] [JacobsonSpace X] [IsNoetherian Y] [JacobsonSpace Y]
    (f : Y ⟶ X) [IsFinite f]
    (qY : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qY]
    (pY : (f ⁻¹ᵁ U).toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]

local notation "MY" => (modulusSystem qY pY)
local notation "QY" => (modulusFamily qY pY)

local notation "V" => (Modulus U)ᵒᵈ
local notation "P" => pullModulusIndex (U := U) f

/-- Continuous pushforward at a fixed index. -/
def modulusStagePush (i : V) : (MY).X ((P) i) →ₜ+ (M).X i :=
  ⟨modulusPush q p f qY pY (OrderDual.ofDual i), continuous_of_discreteTopology⟩

theorem modulusStagePush_natural {i j : V} (h : i ≤ j) (z : (MY).X ((P) j)) :
    modulusStagePush q p f qY pY i ((MY).map (pullModulusIndex_mono f h) z) =
      (M).map h (modulusStagePush q p f qY pY j z) :=
  modulusPush_natural q p (I := OrderDual.ofDual j) (J := OrderDual.ofDual i) h f qY pY z

/-- Finite pushforward on the whole inverse limit of common-modulus quotients. -/
def modulusLimitPush : (MY).inverseLimit →ₜ+ (M).inverseLimit :=
  (MY).addMapOfStages (M) (P) (pullModulusIndex_mono f)
    (modulusStagePush q p f qY pY) (modulusStagePush_natural q p f qY pY)

theorem projection_modulusLimitPush (i : V) (z : (MY).inverseLimit) :
    (M).projection i (modulusLimitPush q p f qY pY z) =
      modulusPush q p f qY pY (OrderDual.ofDual i) ((MY).projection ((P) i) z) := rfl

theorem modulusLimitPush_classOf (a : ZeroCycle (f ⁻¹ᵁ U).toScheme) :
    modulusLimitPush q p f qY pY ((QY).classOf a) = (Q).classOf (ZeroCycle.push (f ∣_ U) a) :=
  (M).ext fun i => modulusPush_cycle q p f qY pY (OrderDual.ofDual i) a

theorem modulusLimitPush_point (x : closedPoints (f ⁻¹ᵁ U).toScheme) :
    modulusLimitPush q p f qY pY ((QY).classOf (ZeroCycle.point x)) =
      (f ∣_ U).residueDegree x.val • (Q).classOf (ZeroCycle.point ((f ∣_ U).onClosedPoints x)) := by
  rw [modulusLimitPush_classOf, ZeroCycle.push_point, map_nsmul]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
