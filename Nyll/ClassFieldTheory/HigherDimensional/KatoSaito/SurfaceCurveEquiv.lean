/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceCommonEquiv
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceComponent

/-! # Comparing first cohomology of the curves with second cohomology of the surface -/

@[expose] public section

noncomputable section

universe u v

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

local notation "g" => interiorCycle e
local notation "ht" => transition_interiorCycle e
local notation "hr" => respectsCurveRelations_interiorCycle q p hd hU

open Topology ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable [IsIntegral U.toScheme] [IsDominant p]
    (hA : MilnorSupport.HasCommonAffine X)
    {L : Type v} [Field L] [NumberField L] [NumberField.IsTotallyComplex L]
    (ι : L →+* U.toScheme.functionField)

local notation "S" => modulusSystem q p
local notation "Q" => modulusFamily q p
local notation "T" => curveCohomologySystem q p

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ U.toScheme)

local notation "B" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))
local notation "seq" => arithmeticSequence_of_dominant p hU z
local notation "R" => reciprocity q p hd hU hA ι z
local notation "W" => Wiesend.Mixed.Classes p
local notation "C" => AddSubgroup.connectedComponentOfZero (W)
local notation "π" => Wiesend.Mixed.reciprocity p z

/-- Identify the inverse limit of the glued curve groups with the
ambient surface class group, without choosing a geometric point. -/
def curveEquiv : (T).inverseLimit ≃ₜ+ classGroup U 2 :=
  (curveCohomologyLimitEquiv q p hU).trans (commonEquiv q p hd hU hA ι)

local notation "E" => curveEquiv q p hd hU hA ι

theorem curveEquiv_apply (a : (T).inverseLimit) :
    (E) a = curveMap q p hd hU ι a :=
  commonEquiv_apply q p hd hU hA ι (curveCohomologyLimitEquiv q p hU a)

theorem curveEquiv_classOf (a : CurveCycleSum p) :
    (E) (curveCohomologyClassOf q p a) = cycle q hd hU (sumCurvePush p a) := by
  rw [curveEquiv_apply, curveMap_classOf]

theorem curveEquiv_symm_sum (a : CurveCycleSum p) :
    (E).symm (cycle q hd hU (sumCurvePush p a)) = curveCohomologyClassOf q p a :=
  (E).symm_apply_eq.mpr (curveEquiv_classOf q p hd hU hA ι a).symm

theorem reciprocity_curveEquiv (a : (T).inverseLimit) :
    (R) ((E) a) = curveCohomologyReciprocity q p ι hU z a :=
  reciprocity_commonEquiv q p hd hU hA ι z (curveCohomologyLimitEquiv q p hU a)

theorem curveEquiv_symm_wiesend (a : W) :
    (E).symm (wiesend q p hd hU a) =
      componentCurveCohomologyEquiv q p ι hU z (QuotientAddGroup.mk a) := by
  apply (E).symm_apply_eq.mpr
  apply (R).injective
  rw [reciprocity_wiesend, reciprocity_curveEquiv]
  exact ((curveCohomologyReciprocity q p ι hU z).apply_symm_apply ((π) a)).symm

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
