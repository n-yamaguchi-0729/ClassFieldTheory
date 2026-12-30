/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceGalois
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveCohomologyReciprocity

/-! # The quotient map from curve cohomology to surface cohomology -/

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
    {L : Type v} [Field L] [NumberField L] [NumberField.IsTotallyComplex L]
    (ι : L →+* U.toScheme.functionField)

local notation "S" => modulusSystem q p
local notation "Q" => modulusFamily q p
local notation "T" => curveCohomologySystem q p

include ι in
theorem existsUnique_commonMap :
    ∃! f : (S).inverseLimit →ₜ+ classGroup U 2,
      ∀ a, f ((Q).classOf a) = cycle q hd hU a :=
  (modulusLift_iff q p e).mpr (exists_modulusRelations_le_interiorCycle_ker q p hd hU ι)

/-- The unique continuous map compatible with cycles. -/
def commonMap : (S).inverseLimit →ₜ+ classGroup U 2 :=
  (existsUnique_commonMap q p hd hU ι).exists.choose

theorem commonMap_classOf (a : ZeroCycle U.toScheme) :
    commonMap q p hd hU ι ((Q).classOf a) = cycle q hd hU a :=
  (existsUnique_commonMap q p hd hU ι).exists.choose_spec a

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ U.toScheme)

theorem commonMap_eq_galois :
    ⇑(commonMap q p hd hU ι) =
      galois q p hd hU z ∘ modulusReciprocity q p ι hU z := by
  apply ((Q).dense_classOf (modulusFamily_surjective q p)).equalizer
    (commonMap q p hd hU ι).continuous
    ((galois q p hd hU z).continuous.comp (modulusReciprocity q p ι hU z).continuous)
  funext a
  change commonMap q p hd hU ι ((Q).classOf a) = galois q p hd hU z
    (modulusReciprocity q p ι hU z ((Q).classOf a))
  rw [commonMap_classOf, modulusReciprocity_classOf, galois_artin]

theorem commonMap_quotient : IsQuotientMap (commonMap q p hd hU ι) := by
  let t := U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)
  rw [commonMap_eq_galois q p hd hU ι t]
  exact (galois_quotient q p hd hU t).comp
    (modulusReciprocity q p ι hU t).toHomeomorph.isQuotientMap

/-- Continuous quotient from the compatible quotients of first relative
cohomology groups on all curves to the ambient second cohomology limit. -/
def curveMap : (T).inverseLimit →ₜ+ classGroup U 2 :=
  ⟨(commonMap q p hd hU ι).toAddMonoidHom.comp
    (curveCohomologyLimitEquiv q p hU).toAddMonoidHom,
    (commonMap q p hd hU ι).continuous.comp
      (curveCohomologyLimitEquiv q p hU).continuous⟩

theorem curveMap_classOf (a : CurveCycleSum p) :
    curveMap q p hd hU ι (curveCohomologyClassOf q p a) =
      cycle q hd hU (sumCurvePush p a) := by
  change commonMap q p hd hU ι (curveCohomologyLimitEquiv q p hU _) = _
  rw [curveCohomologyLimitEquiv_classOf, commonMap_classOf]

theorem curveMap_quotient : IsQuotientMap (curveMap q p hd hU ι) :=
  (commonMap_quotient q p hd hU ι).comp
    (curveCohomologyLimitEquiv q p hU).toHomeomorph.isQuotientMap

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
