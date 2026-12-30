/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersPush

/-! # Modulus change commutes with finite pushforward -/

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

variable {I J : Modulus U} (h : I ≤ J)

/-- The natural quotient homomorphism associated to weakening a modulus. -/
def modulusTransition :
    (M).X (OrderDual.toDual I) →ₜ+ (M).X (OrderDual.toDual J) where
  toFun := (M).map (i := OrderDual.toDual J) (j := OrderDual.toDual I) h
  map_zero' := IsAddGroupSystem.map_zero (S := M)
    (show OrderDual.toDual J ≤ OrderDual.toDual I from h)
  map_add' := IsAddGroupSystem.map_add (S := M)
    (show OrderDual.toDual J ≤ OrderDual.toDual I from h)
  continuous_toFun := continuous_of_discreteTopology

theorem modulusTransition_cycle (z : ZeroCycle U.toScheme) :
    modulusTransition q p h ((Q).map (OrderDual.toDual I) z) =
      (Q).map (OrderDual.toDual J) z := rfl

theorem modulusTransition_projection (z : (M).inverseLimit) :
    modulusTransition q p h ((M).projection (OrderDual.toDual I) z) =
      (M).projection (OrderDual.toDual J) z :=
  (M).projection_compatible z (OrderDual.toDual J) (OrderDual.toDual I) h

variable [IsNoetherian X] [JacobsonSpace X] [IsNoetherian Y] [JacobsonSpace Y]
    (f : Y ⟶ X) [IsFinite f]
    (qY : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qY]
    (pY : (f ⁻¹ᵁ U).toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]

local notation "MY" => (modulusSystem qY pY)
local notation "QY" => (modulusFamily qY pY)

theorem modulusPush_natural (a : (MY).X (OrderDual.toDual (pullModulus f I))) :
    modulusPush q p f qY pY J (modulusTransition qY pY (pullModulus_mono f h) a) =
      modulusTransition q p h (modulusPush q p f qY pY I a) := by
  obtain ⟨z, rfl⟩ := modulusFamily_surjective qY pY (OrderDual.toDual (pullModulus f I)) a
  rw [modulusTransition_cycle, modulusPush_cycle, modulusPush_cycle, modulusTransition_cycle]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
