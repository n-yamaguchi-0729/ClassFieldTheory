/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceStage

/-! # Quotient onto simultaneous curve congruences without restrictions at infinity -/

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

/-- The map defined by descent of the local evaluations, without a
hypothesis on the field of constants. -/
def toCommon : classGroup U 2 →ₜ+ (S).inverseLimit :=
  (existsUnique_lift_of_descent q p hd hU (D) (hs)).exists.choose

local notation "L" => toCommon q p hd hU hA

theorem toCommon_cycle (a : ZeroCycle U.toScheme) :
    (L) (cycle q hd hU a) = (Q).classOf a :=
  (existsUnique_lift_of_descent q p hd hU (D) (hs)).exists.choose_spec a

theorem toCommon_galois (b : B) :
    (L) (galois q p hd hU z b) = (Q).fromGalois seq b := by
  have : T2Space (S).inverseLimit := (S).t2Space_inverseLimit
  have he : (L) ∘ galois q p hd hU z = (Q).fromGalois seq := by
    refine (seq).dense_artin.equalizer ((L).continuous.comp (galois q p hd hU z).continuous)
      ((Q).fromGalois seq).continuous ?_
    funext a
    simp only [Function.comp_apply, galois_artin, toCommon_cycle, CycleFamily.fromGalois_artin]
  exact congrFun he b

theorem toCommon_quotient : IsQuotientMap (L) := by
  let t := U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)
  have : T2Space (S).inverseLimit := (S).t2Space_inverseLimit
  have := compact_classGroup q p hd hU
  apply (L).continuous.isClosedMap.isQuotientMap (L).continuous
  intro a
  obtain ⟨b, rfl⟩ := (Q).surjective_fromGalois (arithmeticSequence_of_dominant p hU t)
    (modulusFamily_surjective q p) a
  exact ⟨_, toCommon_galois q p hd hU hA t b⟩

theorem toCommon_wiesend (a : Wiesend.Mixed.Classes p) :
    (L) (wiesend q p hd hU a) = (Q).fromWiesend a := by
  let t := U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)
  rw [← galois_reciprocity q p hd hU t, toCommon_galois, CycleFamily.fromGalois_reciprocity]

theorem toCommon_henselian (a : HenselianClasses p) :
    (L) (henselian q p hd hU a) = (Q).fromHenselian a :=
  toCommon_wiesend q p hd hU hA (henselianInclusion p a)

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
