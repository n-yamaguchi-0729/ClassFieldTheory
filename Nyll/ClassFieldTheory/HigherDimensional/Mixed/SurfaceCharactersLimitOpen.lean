/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersLimitCofinal
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersLimit
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModulusReciprocity

/-! # Pushforward without extending the map to compactifications

The map of opens may be finite with no given extension. Cofinality of
the source family suffices. In particular the source may be a regular
arithmetic scheme with totally imaginary constants. -/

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

omit [JacobsonSpace X] in
theorem modulusLimit_hom_ext {A : Type*} [AddCommGroup A] [TopologicalSpace A] [T2Space A]
    {u v : (M).inverseLimit →ₜ+ A} (h : ∀ z, u ((Q).classOf z) = v ((Q).classOf z)) :
    u = v :=
  DFunLike.coe_injective (((Q).dense_classOf (modulusFamily_surjective q p)).equalizer
    u.continuous v.continuous (funext h))

/-- The continuous map of cycle limits for a finite morphism on the opens. -/
def modulusOpenPush : (MY).inverseLimit →ₜ+ (M).inverseLimit :=
  (Q).pushOfCofinal (QY) g hc (modulusFamily_surjective qY pY)

local notation "L" => modulusOpenPush q p qY pY g hc

theorem modulusOpenPush_classOf (a : ZeroCycle V.toScheme) :
    (L) ((QY).classOf a) = (Q).classOf (ZeroCycle.push g a) :=
  (Q).pushOfCofinal_classOf (QY) g hc (modulusFamily_surjective qY pY) a

theorem modulusOpenPush_point (x : closedPoints V.toScheme) :
    (L) ((QY).classOf (ZeroCycle.point x)) =
      g.residueDegree x.val • (Q).classOf (ZeroCycle.point (g.onClosedPoints x)) := by
  rw [modulusOpenPush_classOf, ZeroCycle.push_point, map_nsmul]

theorem modulusOpenPush_unique (u : (MY).inverseLimit →ₜ+ (M).inverseLimit)
    (hu : ∀ a, u ((QY).classOf a) = (Q).classOf (ZeroCycle.push g a)) : u = (L) :=
  (Q).pushOfCofinal_unique (QY) g hc (modulusFamily_surjective qY pY) u hu

theorem modulusOpenPush_fromWiesend (a : Classes pY) :
    (L) ((QY).fromWiesend a) = (Q).fromWiesend (push pY p g a) :=
  (Q).pushOfCofinal_fromWiesend (QY) g hc (modulusFamily_surjective qY pY) a

theorem modulusOpenPush_fromHenselian (a : HenselianClasses pY) :
    (L) ((QY).fromHenselian a) = (Q).fromHenselian (henselianPush pY p g a) :=
  (Q).pushOfCofinal_fromHenselian (QY) g hc (modulusFamily_surjective qY pY) a

include hc in
theorem exists_modulusOpenPush_stage (I : Modulus U) :
    ∃ J : Modulus V, (modulusRelations qY pY J).map (ZeroCycle.push g) ≤
      modulusRelations q p I := by
  obtain ⟨j, hj⟩ := (Q).exists_push_stage (QY) g hc (OrderDual.toDual I)
  rw [modulusFamily_ker, ← AddMonoidHom.comap_ker, modulusFamily_ker] at hj
  exact ⟨OrderDual.ofDual j, AddSubgroup.map_le_iff_le_comap.mpr hj⟩

variable {I : Modulus U} {J : Modulus V}
    (h : (modulusRelations qY pY J).map (ZeroCycle.push g) ≤ modulusRelations q p I)

include h in
theorem modulusOpenPushStage_ker_le :
    ((QY).map (OrderDual.toDual J)).ker ≤
      (((Q).map (OrderDual.toDual I)).comp (ZeroCycle.push g)).ker := by
  rw [modulusFamily_ker, ← AddMonoidHom.comap_ker, modulusFamily_ker]
  exact AddSubgroup.map_le_iff_le_comap.mp h

/-- The map at any pair of levels satisfying the pushforward inclusion. -/
def modulusOpenPushStage : (MY).X (OrderDual.toDual J) →+ (M).X (OrderDual.toDual I) :=
  ((QY).map (OrderDual.toDual J)).liftOfSurjective (modulusFamily_surjective qY pY _)
    ⟨((Q).map (OrderDual.toDual I)).comp (ZeroCycle.push g),
      modulusOpenPushStage_ker_le q p qY pY g h⟩

theorem modulusOpenPushStage_cycle (a : ZeroCycle V.toScheme) :
    modulusOpenPushStage q p qY pY g h ((QY).map (OrderDual.toDual J) a) =
      (Q).map (OrderDual.toDual I) (ZeroCycle.push g a) :=
  ((QY).map (OrderDual.toDual J)).liftOfRightInverse_comp_apply _ _
    ⟨((Q).map (OrderDual.toDual I)).comp (ZeroCycle.push g),
      modulusOpenPushStage_ker_le q p qY pY g h⟩ a

theorem projection_modulusOpenPush (a : (MY).inverseLimit) :
    (M).projection (OrderDual.toDual I) ((L) a) =
      modulusOpenPushStage q p qY pY g h ((MY).projection (OrderDual.toDual J) a) :=
  (Q).projection_pushOfCofinal (QY) g hc (modulusFamily_surjective qY pY) _ _ _
    (modulusOpenPushStage_cycle q p qY pY g h) a

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
