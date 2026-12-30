/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceFundamental

/-! # Moving between common curve congruences and surface cohomology -/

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
local notation "hs" => fun I => interiorCycle_surjective_of_isIntegral q hd hU I
local notation "D" => fun I hI => surface_boundaryDescent q p hd hU I hI hA

local notation "hf" => exists_modulusRelations_le_interiorCycle_ker q p hd hU ι
local notation "hg" => exists_interiorCycle_ker_le_modulusRelations q p hd hU hA

/-- The inverse limits of cycles modulo common curve congruences and
of relative cohomology agree. This comparison uses no base point. -/
def commonEquiv : (S).inverseLimit ≃ₜ+ classGroup U 2 :=
  modulusInteriorEquiv q p e (hs) hf hg

local notation "E" => commonEquiv q p hd hU hA ι

theorem commonEquiv_classOf (a : ZeroCycle U.toScheme) :
    (E) ((Q).classOf a) = cycle q hd hU a :=
  modulusInteriorEquiv_classOf q p e (hs) hf hg a

theorem commonEquiv_symm_cycle (a : ZeroCycle U.toScheme) :
    (E).symm (cycle q hd hU a) = (Q).classOf a :=
  modulusInteriorEquiv_symm_cycle q p e (hs) hf hg a

theorem commonEquiv_apply (a : (S).inverseLimit) :
    (E) a = commonMap q p hd hU ι a := by
  have h : ⇑(E) = ⇑(commonMap q p hd hU ι) := by
    apply ((Q).dense_classOf (modulusFamily_surjective q p)).equalizer
      (E).continuous (commonMap q p hd hU ι).continuous
    funext b
    exact (commonEquiv_classOf q p hd hU hA ι b).trans (commonMap_classOf q p hd hU ι b).symm
  exact congrFun h a

local notation "R" => reciprocity q p hd hU hA ι z

theorem reciprocity_commonEquiv (a : (S).inverseLimit) :
    (R) ((E) a) = modulusReciprocity q p ι hU z a := by
  rw [commonEquiv_apply, commonMap_eq_galois q p hd hU ι z, Function.comp_apply]
  exact (R).apply_symm_apply _

theorem commonEquiv_symm_galois (b : B) :
    (E).symm (galois q p hd hU z b) = (modulusReciprocity q p ι hU z).symm b := by
  apply (E).symm_apply_eq.mpr
  apply (R).injective
  rw [reciprocity_commonEquiv, ContinuousAddEquiv.apply_symm_apply]
  exact (R).apply_symm_apply b

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
