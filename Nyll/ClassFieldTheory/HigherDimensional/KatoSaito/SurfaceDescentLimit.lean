/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceReverseCriterion
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceCommon

/-! # Refinement of the curve filtration by surface cohomology -/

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

open Topology ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable [IsIntegral U.toScheme]

local notation "S" => modulusSystem q p
local notation "Q" => modulusFamily q p

variable (hD : ∀ (J : Modulus U) (hJ : J.val.support = U.compl), BoundaryDescent q p hd J hJ)

include hD in
theorem exists_interiorCycle_ker_le_of_descent (J : Modulus U) :
    ∃ I, (interiorCycle e I).ker ≤ modulusRelations q p J := by
  obtain ⟨I, h, he⟩ := exists_fullSupport_le J
  have hi : genericPoint X ∉ I.val.support := by
    let x := genericPoint U.toScheme
    exact (isModulus_iff U _).mp I.property _
      ((genericPoint_specializes x.val).mem_open U.isOpen x.property)
  exact ⟨I, (interiorCycle_ker_le_of_descent q p hd hU I he hi (hD I he)).trans
    (curveRelations_mono p (modulusConditions_mono q p h))⟩

variable (hs : ∀ I, Function.Surjective (interiorCycle (pointDegree q hd hU) I))

include hs hD in
theorem existsUnique_lift_of_descent :
    ∃! f : classGroup U 2 →ₜ+ (S).inverseLimit,
      ∀ a, f (cycle q hd hU a) = (Q).classOf a :=
  (interiorLift_iff q p e hs).mpr (exists_interiorCycle_ker_le_of_descent q p hd hU hD)

variable [IsDominant p]
    {L : Type v} [Field L] [NumberField L] [NumberField.IsTotallyComplex L]
    (ι : L →+* U.toScheme.functionField)
    (hr : ∀ I, RespectsCurveRelations p (interiorCycle (pointDegree q hd hU) I))

include hD ι in
theorem cofinal_of_descent : (cycleFamily p g ht hr).Cofinal := by
  apply (cofinal_iff_modulus q p ι hU _).mpr
  intro J
  obtain ⟨I, hI⟩ := exists_interiorCycle_ker_le_of_descent q p hd hU hD J
  exact ⟨OrderDual.toDual I, hI⟩

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
