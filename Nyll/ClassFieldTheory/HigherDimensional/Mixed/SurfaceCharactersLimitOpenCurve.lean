/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersLimitFunctor
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersLimitCurve

/-!
# Finite pushforward on the limit of curve cohomology for open schemes

The finite morphism need only be given on the open parts. At a fixed target modulus
one may take any source modulus whose relations push forward to relations on the target.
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

/-- The pushforward on relative curve cohomology limits, using cofinality at the source. -/
def curveCohomologyOpenPush : (TY).inverseLimit →ₜ+ (T).inverseLimit :=
  ⟨(Z).symm.toAddEquiv.toAddMonoidHom.comp
    ((L).toAddMonoidHom.comp (ZY).toAddEquiv.toAddMonoidHom),
      (Z).symm.continuous.comp ((L).continuous.comp (ZY).continuous)⟩

local notation "Φ" => curveCohomologyOpenPush q p qY pY g hc hU hV

theorem curveCohomologyLimitEquiv_openPush (a : (TY).inverseLimit) :
    (Z) ((Φ) a) = (L) ((ZY) a) :=
  (Z).apply_symm_apply _

theorem curveCohomologyOpenPush_classOf (a : CurveCycleSum pY) :
    (Z) ((Φ) (curveCohomologyClassOf qY pY a)) =
      (Q).classOf (ZeroCycle.push g (sumCurvePush pY a)) := by
  rw [curveCohomologyLimitEquiv_openPush, curveCohomologyLimitEquiv_classOf,
    modulusOpenPush_classOf]

theorem curveCohomologyOpenPush_classOf_eq (a : CurveCycleSum pY) (b : CurveCycleSum p)
    (hb : ZeroCycle.push g (sumCurvePush pY a) = sumCurvePush p b) :
    (Φ) (curveCohomologyClassOf qY pY a) = curveCohomologyClassOf q p b := by
  apply (Z).injective
  rw [curveCohomologyOpenPush_classOf, hb, curveCohomologyLimitEquiv_classOf]

variable {I : Modulus U} {J : Modulus V}
    (h : (modulusRelations qY pY J).map (ZeroCycle.push g) ≤ modulusRelations q p I)

local notation "i₀" => OrderDual.toDual I
local notation "j₀" => OrderDual.toDual J

/-- Pushforward on the curve cohomology presentation at two compatible moduli. -/
def curveCohomologyOpenPushStage : (TY).X j₀ →ₜ+ (T).X i₀ :=
  ⟨((E) i₀).symm.toAddEquiv.toAddMonoidHom.comp
    ((modulusOpenPushStage q p qY pY g h).comp ((EY) j₀).toAddEquiv.toAddMonoidHom),
      continuous_of_discreteTopology⟩

local notation "Ψ" => curveCohomologyOpenPushStage q p qY pY g hU hV h

theorem curveCohomologyStage_openPush (a : (TY).X j₀) :
    (E) i₀ ((Ψ) a) = modulusOpenPushStage q p qY pY g h ((EY) j₀ a) :=
  ((E) i₀).apply_symm_apply _

theorem curveCohomologyOpenPushStage_class (a : CurveCycleSum pY) :
    (E) i₀ ((Ψ) (curveCohomologyClass qY pY J a)) =
      (Q).map i₀ (ZeroCycle.push g (sumCurvePush pY a)) := by
  refine (curveCohomologyStage_openPush q p qY pY g hU hV h _).trans ?_
  exact (congrArg (modulusOpenPushStage q p qY pY g h)
    (curveCohomologyStage_class qY pY hV j₀ a)).trans
      (modulusOpenPushStage_cycle q p qY pY g h _)

theorem projection_curveCohomologyOpenPush (a : (TY).inverseLimit) :
    (T).projection i₀ ((Φ) a) = (Ψ) ((TY).projection j₀ a) := by
  apply ((E) i₀).injective
  rw [← projection_curveCohomologyLimitEquiv, curveCohomologyLimitEquiv_openPush,
    projection_modulusOpenPush q p qY pY g hc h, projection_curveCohomologyLimitEquiv,
    curveCohomologyStage_openPush]

theorem curveCohomologyOpenPushStage_natural {I' : Modulus U} {J' : Modulus V}
    (h' : (modulusRelations qY pY J').map (ZeroCycle.push g) ≤ modulusRelations q p I')
    (u : I ≤ I') (v : J ≤ J') (a : (TY).X j₀) :
    curveCohomologyOpenPushStage q p qY pY g hU hV h'
      ((TY).map (i := OrderDual.toDual J') (j := j₀) v a) =
        (T).map (i := OrderDual.toDual I') (j := i₀) u ((Ψ) a) := by
  apply ((E) (OrderDual.toDual I')).injective
  refine (curveCohomologyStage_openPush q p qY pY g hU hV h' _).trans ?_
  refine (congrArg (modulusOpenPushStage q p qY pY g h')
    (curveCohomologyStage_natural qY pY hV (i := OrderDual.toDual J') (j := j₀) v a)).trans ?_
  refine (modulusOpenPushStage_natural q p qY pY g h h' u v ((EY) j₀ a)).trans ?_
  symm
  refine (curveCohomologyStage_natural q p hU (i := OrderDual.toDual I') (j := i₀)
    u ((Ψ) a)).trans ?_
  exact congrArg ((M).map (i := OrderDual.toDual I') (j := i₀) u)
    (curveCohomologyStage_openPush q p qY pY g hU hV h a)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
