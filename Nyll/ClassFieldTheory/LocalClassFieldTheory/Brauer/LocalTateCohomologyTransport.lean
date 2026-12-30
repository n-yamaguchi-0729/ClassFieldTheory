/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTateDualTransport

/-! # Cohomology and the arithmetic trace under embedded field extensions -/

@[expose] public section

open scoped ValuativeRel
open CategoryTheory ContinuousCohomology LocalFieldTheory TopRep

noncomputable section

namespace ClassFieldTheory.Brauer

attribute [local instance] separableAbsoluteGalois_locallyCompact

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ+)

local notation "Γabs" => Gal(SeparableClosure K/K)
local notation "Mu" => separableMuTopRep K n
local notation "D" A:arg => discreteLinearDual (R := ℤ) (G := Γabs) A Mu
local notation "Hcoh" => _root_.continuousCohomology (k := ℤ)

variable (A : TopRep.{u} ℤ Gal(SeparableClosure K/K)) [DiscreteTopology A]
variable (hn : ((n : ℕ) : K) ≠ 0)

local instance (U : OpenSubgroup Gal(SeparableClosure K/K)) :
    LocallyCompactSpace U.toSubgroup := U.isClosed.locallyCompactSpace

local notation "ev" => discreteLinearDualIntEvaluation A Mu
private theorem trace_comp_apply {X Y Z : Type*}
    [AddZeroClass X] [AddZeroClass Y] [AddZeroClass Z]
    (f : Y ≃+ Z) (g : X →+ Y) (x : X) : f.toAddMonoidHom.comp g x = f (g x) := rfl

private theorem openLocalTateTrace_apply (H : OpenSubgroup Γabs)
    (x : Hcoh 2 (TopRep.res H.toSubgroup.subtype Mu)) :
    openLocalTateTrace K n H hn x = localKummerTrace K n hn (corestrict Mu H 2 x) :=
  trace_comp_apply (localKummerTrace K n hn) (corestrict Mu H 2) x

section Embedded

attribute [local instance] canonicalSeparableClosureAlgebra stageSeparableClosureAlgebra
  embeddedTateCoefficients_discrete

variable (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E]
variable (j : SeparableClosure K ≃ₐ[E] SeparableClosure E)

local notation "S" => stageOpenFixingSubgroup K E
local notation "I" => OpenSubgroup.toSubgroup S
local notation "e" => embeddedAbsoluteRestrictionEquiv K E j
local notation "RS" X => TopRep.res (Subgroup.subtype I) X

local notation "V" => embeddedTateCoefficients K A E j
local notation "MuE" => separableMuTopRep E n
local notation "DE" =>
  discreteLinearDual (G := Gal(SeparableClosure E/E)) (V) (MuE)

/-- Identify the restricted coefficients over the embedded field. -/
def embeddedTateCoefficientIso :=
  discreteCoefficientIsoOfBijective (restrictionInverseHom (e) (RS A))
    (Function.bijective_id : Function.Bijective (id : A → A))

/-- Identify the corresponding restricted Tate duals. -/
def embeddedTateDualIso :=
  discreteCoefficientIsoOfBijective (embeddedTateDualTransport K n A E j)
    (embeddedTateDualTransport_bijective K n A E j)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem embeddedTatePairing_evaluation (a : V) (b : DE) :
    embeddedMuTransport K E j n (discreteLinearDualIntEvaluation V MuE a b) =
      ev ((embeddedTateCoefficientIso K A E j).hom a)
        ((embeddedTateDualIso K n A E j).hom b) := rfl

/-- Transport cohomology along the coefficient identification. -/
def embeddedTateCoefficientCohomologyMap (i : ℕ) :
    Hcoh i V →+ Hcoh i (RS A) :=
  (map (X := V) (Y := RS A) (embeddedAbsoluteRestrictionInverseHom K E j)
    (embeddedTateCoefficientIso K A E j).hom i).hom.toLinearMap.toAddMonoidHom

/-- Transport cohomology along the Tate dual identification. -/
def embeddedTateDualCohomologyMap (i : ℕ) :
    Hcoh i DE →+ Hcoh i (RS (D A)) :=
  (map (X := DE) (Y := RS (D A)) (embeddedAbsoluteRestrictionInverseHom K E j)
    (embeddedTateDualIso K n A E j).hom i).hom.toLinearMap.toAddMonoidHom

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem embeddedTateCoefficientCohomologyMap_bijective (i : ℕ) :
    Function.Bijective (embeddedTateCoefficientCohomologyMap K A E j i) :=
  map_bijective_of_groupEquiv (e).symm (embeddedTateCoefficientIso K A E j) i

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [DiscreteTopology ↑A] in
theorem embeddedTateDualCohomologyMap_bijective (i : ℕ) :
    Function.Bijective (embeddedTateDualCohomologyMap K n A E j i) :=
  map_bijective_of_groupEquiv (e).symm (embeddedTateDualIso K n A E j) i

attribute [local instance] embeddedStageSpectralNormedField embeddedStageSpectralValuativeRel
  embeddedStageSpectralLocalField

theorem embeddedTateTrace_map (hnE : ((n : ℕ) : E) ≠ 0)
    (x : Hcoh 2 MuE) :
    openLocalTateTrace K n S hn (embeddedMuCohomologyTransport K E j n x) =
      localKummerTrace E n hnE x :=
  (openLocalTateTrace_apply K n hn S (embeddedMuCohomologyTransport K E j n x)).trans
    (localKummerTrace_embeddedCorestriction K E j n hn hnE x)

end Embedded

end ClassFieldTheory.Brauer
