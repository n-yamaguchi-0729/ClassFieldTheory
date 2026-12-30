/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.EmbeddedKummerTrace
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalCohomologicalDimension
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTatePairingDevissage
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTatePrimeTarget
public import Nyll.GaloisCohomology.Topology.ContinuousRestrictionEquiv

/-! # Open-subgroup Tate pairings and descent at prime-to-exponent index -/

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
  (H : OpenSubgroup Gal(SeparableClosure K/K))
variable (hn : ((n : ℕ) : K) ≠ 0)

local instance (U : OpenSubgroup Gal(SeparableClosure K/K)) :
    LocallyCompactSpace U.toSubgroup := U.isClosed.locallyCompactSpace

local notation "R" X => TopRep.res H.toSubgroup.subtype X
local notation "ev" => discreteLinearDualIntEvaluation A Mu
local notation "evCont" => discreteLinearDualIntEvaluation_continuous A Mu
local notation "evEquiv" => discreteLinearDualIntEvaluation_equivariant A Mu

/-- Postcompose a biadditive pairing with an additive trace and curry it. -/
def pairingAdjointWithTrace {X Y Z T : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup T]
    (f : Z →+ T) (p : X → Y → Z)
    (hl : ∀ a a' b, p (a + a') b = p a b + p a' b)
    (hr : ∀ a b b', p a (b + b') = p a b + p a b') : X →+ (Y →+ T) :=
  pairingAdjoint (fun a b => f (p a b))
    (fun a a' b => (congrArg f (hl a a' b)).trans (map_add f _ _))
    (fun a b b' => (congrArg f (hr a b b')).trans (map_add f _ _))

/-- The arithmetic trace on the open-subgroup cohomology, defined using corestriction. -/
def openLocalTateTrace : Hcoh 2 (R Mu) →+ ZMod (n : ℕ) :=
  (localKummerTrace K n hn).toAddMonoidHom.comp (corestrict Mu H 2)

/-- The degree-zero pairing on the original open-subgroup cochains, with trace by corestriction. -/
def openLocalTatePairingZeroAdjoint : Hcoh 0 (R A) →+ (Hcoh 2 (R (D A)) →+ ZMod (n : ℕ)) := by
  let h (g : ↥H.toSubgroup) := evEquiv (g : Γabs)
  exact pairingAdjointWithTrace (openLocalTateTrace K n H hn)
    (cupZeroTwo (A := R A) (B := R (D A)) (C := R Mu) ev evCont h)
    (cupZeroTwo_add_left (A := R A) (B := R (D A)) (C := R Mu) ev evCont h)
    (cupZeroTwo_add_right (A := R A) (B := R (D A)) (C := R Mu) ev evCont h)

/-- The degree-one pairing on the original open-subgroup cochains, with trace by corestriction. -/
def openLocalTatePairingOneAdjoint : Hcoh 1 (R A) →+ (Hcoh 1 (R (D A)) →+ ZMod (n : ℕ)) := by
  let h (g : ↥H.toSubgroup) := evEquiv (g : Γabs)
  exact pairingAdjointWithTrace (openLocalTateTrace K n H hn)
    (cupOneOne (A := R A) (B := R (D A)) (C := R Mu) ev evCont h)
    (cupOneOne_add_left (A := R A) (B := R (D A)) (C := R Mu) ev evCont h)
    (cupOneOne_add_right (A := R A) (B := R (D A)) (C := R Mu) ev evCont h)

/-- The degree-two pairing on the original open-subgroup cochains, with trace by corestriction. -/
def openLocalTatePairingTwoAdjoint : Hcoh 2 (R A) →+ (Hcoh 0 (R (D A)) →+ ZMod (n : ℕ)) := by
  let h (g : ↥H.toSubgroup) := evEquiv (g : Γabs)
  exact pairingAdjointWithTrace (openLocalTateTrace K n H hn)
    (cupTwoZero (A := R A) (B := R (D A)) (C := R Mu) ev evCont h)
    (cupTwoZero_add_left (A := R A) (B := R (D A)) (C := R Mu) ev evCont h)
    (cupTwoZero_add_right (A := R A) (B := R (D A)) (C := R Mu) ev evCont h)

/-- The three perfect pairings descend through the actual restriction and
corestriction whenever the open subgroup has index prime to the exponent. -/
theorem localTatePairingAdjoints_bijective_of_primeToIndex_openSubgroup
    [Fact (n : ℕ).Prime] (hindex : ¬ (n : ℕ) ∣ H.toSubgroup.index)
    (hA : ∀ a : A, (n : ℕ) • a = 0)
    (hzero : Function.Bijective (openLocalTatePairingZeroAdjoint K n A H hn))
    (hone : Function.Bijective (openLocalTatePairingOneAdjoint K n A H hn))
    (htwo : Function.Bijective (openLocalTatePairingTwoAdjoint K n A H hn)) :
    Function.Bijective (localTatePairingZeroAdjoint K n A hn) ∧
      Function.Bijective (localTatePairingOneAdjoint K n A hn) ∧
      Function.Bijective (localTatePairingTwoAdjoint K n A hn) := by
  let f := localKummerTrace K n hn
  have hD := separableMu_dual_nsmul_eq_zero K n A
  have hcohA (i : ℕ) := nsmul_continuousCohomology_eq_zero_of_coefficients A n hA i
  have hcohD (i : ℕ) := nsmul_continuousCohomology_eq_zero_of_coefficients (D A) n hD i
  have hcohD' (i : ℕ) := nsmul_continuousCohomology_eq_zero_of_coefficients (R (D A)) n hD i
  constructor
  · exact bijective_addHom_pairing_of_primeToIndex n H.toSubgroup.index hindex
      (localTatePairingZeroAdjoint K n A hn) (openLocalTatePairingZeroAdjoint K n A H hn)
      (openRestriction A H 0) (openRestriction (D A) H 2) (corestrict A H 0) (corestrict (D A) H 2)
      (hcohA 0) (hcohD 2) (hcohD' 2)
      (corestrict_openRestriction_zero A H) (corestrict_openRestriction_two (D A) H)
      (fun a b => congrArg f (corestrict_cupZeroTwo_left H ev evCont evEquiv a b))
      (fun a b => congrArg f (corestrict_cupZeroTwo_right H ev evCont evEquiv a b)) hzero
  · constructor
    · exact bijective_addHom_pairing_of_primeToIndex n H.toSubgroup.index hindex
        (localTatePairingOneAdjoint K n A hn) (openLocalTatePairingOneAdjoint K n A H hn)
        (openRestriction A H 1) (openRestriction (D A) H 1)
        (corestrict A H 1) (corestrict (D A) H 1)
        (hcohA 1) (hcohD 1) (hcohD' 1)
        (corestrict_openRestriction_one H A) (corestrict_openRestriction_one H (D A))
        (fun a b => congrArg f (corestrict_cupOneOne_left H ev evCont evEquiv a b))
        (fun a b => congrArg f (corestrict_cupOneOne_right H ev evCont evEquiv a b)) hone
    · exact bijective_addHom_pairing_of_primeToIndex n H.toSubgroup.index hindex
        (localTatePairingTwoAdjoint K n A hn) (openLocalTatePairingTwoAdjoint K n A H hn)
        (openRestriction A H 2) (openRestriction (D A) H 0)
        (corestrict A H 2) (corestrict (D A) H 0)
        (hcohA 2) (hcohD 0) (hcohD' 0)
        (corestrict_openRestriction_two A H) (corestrict_openRestriction_zero (D A) H)
        (fun a b => congrArg f (corestrict_cupTwoZero_left H ev evCont evEquiv a b))
        (fun a b => congrArg f (corestrict_cupTwoZero_right H ev evCont evEquiv a b)) htwo

end ClassFieldTheory.Brauer
