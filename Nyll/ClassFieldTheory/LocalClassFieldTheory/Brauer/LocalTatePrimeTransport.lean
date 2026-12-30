/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTateCohomologyTransport

/-! # Transport of the local Tate pairings through embedded fields -/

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
local notation "evCont" => discreteLinearDualIntEvaluation_continuous A Mu
local notation "evEquiv" => discreteLinearDualIntEvaluation_equivariant A Mu

private theorem bijective_pairing_of_transport {X Y X' Y' : Type u} {T : Type*}
    [AddZeroClass X] [AddZeroClass Y] [AddZeroClass X'] [AddZeroClass Y'] [AddCommMonoid T]
    (P : X →+ (Y →+ T)) (P' : X' →+ (Y' →+ T))
    (s : X →+ X') (t : Y →+ Y') (hs : Function.Bijective s) (ht : Function.Bijective t)
    (h : ∀ a b, P' (s a) (t b) = P a b) (hP : Function.Bijective P) : Function.Bijective P' := by
  constructor
  · intro a b hab
    obtain ⟨a, rfl⟩ := hs.surjective a
    obtain ⟨b, rfl⟩ := hs.surjective b
    apply congrArg s
    apply hP.injective
    exact AddMonoidHom.ext fun x =>
      (h a x).symm.trans ((DFunLike.congr_fun hab (t x)).trans (h b x))
  · intro l
    obtain ⟨a, ha⟩ := hP.surjective (l.comp t)
    refine ⟨s a, AddMonoidHom.ext fun y => ?_⟩
    obtain ⟨b, rfl⟩ := ht.surjective y
    exact (h a b).trans (DFunLike.congr_fun ha b)

section Embedded

attribute [local instance] canonicalSeparableClosureAlgebra stageSeparableClosureAlgebra
  embeddedTateCoefficients_discrete

variable (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E]
variable (j : SeparableClosure K ≃ₐ[E] SeparableClosure E)

local notation "S" => stageOpenFixingSubgroup K E
local notation "I" => OpenSubgroup.toSubgroup S
local notation "RS" X => TopRep.res (Subgroup.subtype I) X

local notation "V" => embeddedTateCoefficients K A E j
local notation "MuE" => separableMuTopRep E n
local notation "DE" =>
  discreteLinearDual (G := Gal(SeparableClosure E/E)) (V) (MuE)

local notation "upperPairing" => discreteLinearDualIntEvaluation V MuE
local notation "upperPairingContinuous" => discreteLinearDualIntEvaluation_continuous V MuE
local notation "upperPairingEquivariant" => discreteLinearDualIntEvaluation_equivariant V MuE

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem embeddedTateZeroCup_map (a : Hcoh 0 V) (b : Hcoh 2 DE) :
    embeddedMuCohomologyTransport K E j n
      (cupZeroTwo (A := V) (B := DE) (C := MuE)
        upperPairing upperPairingContinuous upperPairingEquivariant a b) =
    cupZeroTwo (A := RS A) (B := RS (D A)) (C := RS Mu) ev evCont
      (fun σ : I => evEquiv (σ : Γabs))
      (embeddedTateCoefficientCohomologyMap K A E j 0 a)
      (embeddedTateDualCohomologyMap K n A E j 2 b) :=
  map_cupZeroTwo (A := V) (B := DE) (C := MuE)
    (A' := RS A) (B' := RS (D A)) (C' := RS Mu)
    upperPairing upperPairingContinuous upperPairingEquivariant
    (embeddedAbsoluteRestrictionInverseHom K E j)
    (embeddedTateCoefficientIso K A E j).hom (embeddedTateDualIso K n A E j).hom
    (embeddedMuTransport K E j n) ev evCont (fun σ : I => evEquiv (σ : Γabs))
    (embeddedTatePairing_evaluation K n A E j) a b

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem embeddedTateOneCup_map (a : Hcoh 1 V) (b : Hcoh 1 DE) :
    embeddedMuCohomologyTransport K E j n
      (cupOneOne (A := V) (B := DE) (C := MuE)
        upperPairing upperPairingContinuous upperPairingEquivariant a b) =
    cupOneOne (A := RS A) (B := RS (D A)) (C := RS Mu) ev evCont
      (fun σ : I => evEquiv (σ : Γabs))
      (embeddedTateCoefficientCohomologyMap K A E j 1 a)
      (embeddedTateDualCohomologyMap K n A E j 1 b) :=
  map_cupOneOne (A := V) (B := DE) (C := MuE)
    (A' := RS A) (B' := RS (D A)) (C' := RS Mu)
    upperPairing upperPairingContinuous upperPairingEquivariant
    (embeddedAbsoluteRestrictionInverseHom K E j)
    (embeddedTateCoefficientIso K A E j).hom (embeddedTateDualIso K n A E j).hom
    (embeddedMuTransport K E j n) ev evCont (fun σ : I => evEquiv (σ : Γabs))
    (embeddedTatePairing_evaluation K n A E j) a b

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem embeddedTateTwoCup_map (a : Hcoh 2 V) (b : Hcoh 0 DE) :
    embeddedMuCohomologyTransport K E j n
      (cupTwoZero (A := V) (B := DE) (C := MuE)
        upperPairing upperPairingContinuous upperPairingEquivariant a b) =
    cupTwoZero (A := RS A) (B := RS (D A)) (C := RS Mu) ev evCont
      (fun σ : I => evEquiv (σ : Γabs))
      (embeddedTateCoefficientCohomologyMap K A E j 2 a)
      (embeddedTateDualCohomologyMap K n A E j 0 b) :=
  map_cupTwoZero (A := V) (B := DE) (C := MuE)
    (A' := RS A) (B' := RS (D A)) (C' := RS Mu)
    upperPairing upperPairingContinuous upperPairingEquivariant
    (embeddedAbsoluteRestrictionInverseHom K E j)
    (embeddedTateCoefficientIso K A E j).hom (embeddedTateDualIso K n A E j).hom
    (embeddedMuTransport K E j n) ev evCont (fun σ : I => evEquiv (σ : Γabs))
    (embeddedTatePairing_evaluation K n A E j) a b

attribute [local instance] embeddedStageSpectralNormedField embeddedStageSpectralValuativeRel
  embeddedStageSpectralLocalField

private theorem embeddedTateZeroAdjoint_bijective
    (hnE : ((n : ℕ) : E) ≠ 0) :
    let lower := openLocalTatePairingZeroAdjoint K n A S hn
    let upper := localTatePairingZeroAdjoint E n V hnE
    Function.Bijective upper → Function.Bijective lower := by
  intro lower upper hb
  let f := embeddedTateCoefficientCohomologyMap K A E j 0
  let g := embeddedTateDualCohomologyMap K n A E j 2
  have hf := embeddedTateCoefficientCohomologyMap_bijective K A E j 0
  have hg := embeddedTateDualCohomologyMap_bijective K n A E j 2
  refine bijective_pairing_of_transport upper lower f g hf hg ?_ hb
  intro a b
  let trace := openLocalTateTrace K n S hn
  have hcup := congrArg trace (embeddedTateZeroCup_map K n A E j a b).symm
  exact hcup.trans (embeddedTateTrace_map K n hn E j hnE _)

private theorem embeddedTateOneAdjoint_bijective
    (hnE : ((n : ℕ) : E) ≠ 0) :
    let lower := openLocalTatePairingOneAdjoint K n A S hn
    let upper := localTatePairingOneAdjoint E n V hnE
    Function.Bijective upper → Function.Bijective lower := by
  intro lower upper hb
  let f := embeddedTateCoefficientCohomologyMap K A E j 1
  let g := embeddedTateDualCohomologyMap K n A E j 1
  have hf := embeddedTateCoefficientCohomologyMap_bijective K A E j 1
  have hg := embeddedTateDualCohomologyMap_bijective K n A E j 1
  refine bijective_pairing_of_transport upper lower f g hf hg ?_ hb
  intro a b
  let trace := openLocalTateTrace K n S hn
  have hcup := congrArg trace (embeddedTateOneCup_map K n A E j a b).symm
  exact hcup.trans (embeddedTateTrace_map K n hn E j hnE _)

private theorem embeddedTateTwoAdjoint_bijective
    (hnE : ((n : ℕ) : E) ≠ 0) :
    let lower := openLocalTatePairingTwoAdjoint K n A S hn
    let upper := localTatePairingTwoAdjoint E n V hnE
    Function.Bijective upper → Function.Bijective lower := by
  intro lower upper hb
  let f := embeddedTateCoefficientCohomologyMap K A E j 2
  let g := embeddedTateDualCohomologyMap K n A E j 0
  have hf := embeddedTateCoefficientCohomologyMap_bijective K A E j 2
  have hg := embeddedTateDualCohomologyMap_bijective K n A E j 0
  refine bijective_pairing_of_transport upper lower f g hf hg ?_ hb
  intro a b
  let trace := openLocalTateTrace K n S hn
  have hcup := congrArg trace (embeddedTateTwoCup_map K n A E j a b).symm
  exact hcup.trans (embeddedTateTrace_map K n hn E j hnE _)

/-- The perfect pairings for the embedded finite extension transport to the
actual open fixing subgroup, with the same local arithmetic trace. -/
theorem openLocalTatePairingAdjoints_bijective_of_embedded
    (hnE : ((n : ℕ) : E) ≠ 0)
    (hzero : Function.Bijective (localTatePairingZeroAdjoint E n V hnE))
    (hone : Function.Bijective (localTatePairingOneAdjoint E n V hnE))
    (htwo : Function.Bijective (localTatePairingTwoAdjoint E n V hnE)) :
    Function.Bijective (openLocalTatePairingZeroAdjoint K n A S hn) ∧
      Function.Bijective (openLocalTatePairingOneAdjoint K n A S hn) ∧
      Function.Bijective (openLocalTatePairingTwoAdjoint K n A S hn) := by
  exact ⟨embeddedTateZeroAdjoint_bijective K n A hn E j hnE hzero,
    embeddedTateOneAdjoint_bijective K n A hn E j hnE hone,
    embeddedTateTwoAdjoint_bijective K n A hn E j hnE htwo⟩

end Embedded

end ClassFieldTheory.Brauer
