/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceQuotient
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceCommonEquiv

/-! # Projection of the comparison to a prescribed modulus -/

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

local notation "S" => modulusSystem q p
local notation "Q" => modulusFamily q p
local notation "T" => curveCohomologySystem q p

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ U.toScheme)

local notation "B" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))
local notation "seq" => arithmeticSequence_of_dominant p hU z
local notation "hs" => fun I => interiorCycle_surjective_of_isIntegral q hd hU I
local notation "D" => fun I hI => surface_boundaryDescent q p hd hU I hI hA

local notation "P" => toCommon q p hd hU hA

theorem projection_toCommon (I : Modulus U) (hI : I.val.support = U.compl)
    (a : classGroup U 2) :
    (S).projection (OrderDual.toDual I) ((P) a) =
      toModulus q p hd hU hA I hI (projection U 2 I a) := by
  have he :
      (S).projection (OrderDual.toDual I) ∘ (P) =
        toModulus q p hd hU hA I hI ∘ projection U 2 I := by
    refine (dense_cycle q p hd hU).equalizer
      (((S).continuous_projection _).comp (P).continuous)
      ((continuous_of_discreteTopology (f := toModulus q p hd hU hA I hI)).comp
        (continuous_projection U 2 I)) ?_
    funext b
    simp only [Function.comp_apply, toCommon_cycle, projection_cycle, toModulus_cycle,
      CycleFamily.projection_classOf]
  exact congrFun he a

variable {F : Type v} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (ι : F →+* U.toScheme.functionField)

theorem commonEquiv_symm (a : classGroup U 2) :
    (commonEquiv q p hd hU hA ι).symm a = (P) a := by
  have : T2Space (S).inverseLimit := (S).t2Space_inverseLimit
  have he : ⇑(commonEquiv q p hd hU hA ι).symm = ⇑(P) := by
    refine (dense_cycle q p hd hU).equalizer
      (commonEquiv q p hd hU hA ι).symm.continuous (P).continuous ?_
    funext b
    simp only [Function.comp_apply, commonEquiv_symm_cycle, toCommon_cycle]
  exact congrFun he a

theorem toModulus_projection_commonMap (I : Modulus U) (hI : I.val.support = U.compl)
    (a : (S).inverseLimit) :
    toModulus q p hd hU hA I hI (projection U 2 I (commonMap q p hd hU ι a)) =
      (S).projection (OrderDual.toDual I) a := by
  rw [← projection_toCommon, ← commonEquiv_symm q p hd hU hA ι,
    ← commonEquiv_apply q p hd hU hA ι, ContinuousAddEquiv.symm_apply_apply]

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
