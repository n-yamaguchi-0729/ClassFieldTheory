/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersLimit
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveCohomologyReciprocity

/-! # Finite pushforward on the inverse system of curve cohomology -/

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

/-- Transport the pushforward of cycles to the presentation by relative
first cohomology of the curves, at the specified modulus. -/
def curveCohomologyStagePush (i : V) : (TY).X ((P) i) →ₜ+ (T).X i :=
  ⟨((E) i).symm.toAddEquiv.toAddMonoidHom.comp
    ((modulusStagePush q p f qY pY i).toAddMonoidHom.comp
      ((EY) ((P) i)).toAddEquiv.toAddMonoidHom), continuous_of_discreteTopology⟩

local notation "L" => curveCohomologyStagePush q p f qY pY hU hV

theorem curveCohomologyStage_push (i : V) (a : (TY).X ((P) i)) :
    (E) i ((L) i a) = modulusStagePush q p f qY pY i ((EY) ((P) i) a) :=
  ((E) i).apply_symm_apply _

theorem curveCohomologyStagePush_class (i : V) (a : CurveCycleSum pY) :
    (E) i ((L) i (curveCohomologyClass qY pY (OrderDual.ofDual ((P) i)) a)) =
      (Q).map i (ZeroCycle.push (f ∣_ U) (sumCurvePush pY a)) := by
  refine (curveCohomologyStage_push q p f qY pY hU hV i _).trans ?_
  exact (congrArg (modulusStagePush q p f qY pY i)
    (curveCohomologyStage_class qY pY hV ((P) i) a)).trans
      (modulusPush_cycle q p f qY pY (OrderDual.ofDual i) _)

theorem curveCohomologyStagePush_natural {i j : V} (h : i ≤ j) (z : (TY).X ((P) j)) :
    (L) i ((TY).map (pullModulusIndex_mono f h) z) = (T).map h ((L) j z) := by
  apply ((E) i).injective
  rw [curveCohomologyStage_push, curveCohomologyStage_natural,
    curveCohomologyStage_natural, curveCohomologyStage_push, modulusStagePush_natural]

/-- The compatible continuous pushforward between the two curve cohomology limits. -/
def curveCohomologyLimitPush : (TY).inverseLimit →ₜ+ (T).inverseLimit :=
  (TY).addMapOfStages (T) (P) (pullModulusIndex_mono f) (L)
    (curveCohomologyStagePush_natural q p f qY pY hU hV)

local notation "λ₁" => curveCohomologyLimitPush q p f qY pY hU hV

theorem projection_curveCohomologyLimitPush (i : V) (a : (TY).inverseLimit) :
    (T).projection i ((λ₁) a) = (L) i ((TY).projection ((P) i) a) := rfl

theorem curveCohomologyLimitEquiv_push (a : (TY).inverseLimit) :
    (Z) ((λ₁) a) = modulusLimitPush q p f qY pY ((ZY) a) :=
  (M).ext fun i => curveCohomologyStage_push q p f qY pY hU hV i
    ((TY).projection ((P) i) a)

theorem curveCohomologyLimitPush_classOf (a : CurveCycleSum pY) :
    (Z) ((λ₁) (curveCohomologyClassOf qY pY a)) =
      (Q).classOf (ZeroCycle.push (f ∣_ U) (sumCurvePush pY a)) := by
  rw [curveCohomologyLimitEquiv_push, curveCohomologyLimitEquiv_classOf, modulusLimitPush_classOf]

theorem curveCohomologyLimitPush_classOf_eq (a : CurveCycleSum pY) (b : CurveCycleSum p)
    (hb : ZeroCycle.push (f ∣_ U) (sumCurvePush pY a) = sumCurvePush p b) :
    (λ₁) (curveCohomologyClassOf qY pY a) = curveCohomologyClassOf q p b := by
  apply (Z).injective
  rw [curveCohomologyLimitPush_classOf, hb, curveCohomologyLimitEquiv_classOf]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
