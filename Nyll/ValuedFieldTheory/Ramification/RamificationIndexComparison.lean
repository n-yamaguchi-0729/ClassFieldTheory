/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.Extensions
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.RamificationInvariants
public import Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.Theory.ExponentialValuations

/-!
# Comparing exponential and canonical ramification indices

This module compares the exponential-valuation presentation of ramification
with the canonical complete-DVF presentation.  The comparison is independent
of any cyclotomic or Kronecker--Weber hypotheses.
-/

@[expose] public section

noncomputable section

universe u v w x

namespace RamificationTheory

open ValuationTheory.DiscreteValuationField
open AlgebraicNumberTheory.Valuations

private theorem ramificationIdx_congr
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {V V' : Subring K} {W W' : Subring L}
    [IsLocalRing W] [IsLocalRing W'] [a : Algebra V W] [a' : Algebra V' W']
    (hV : V = V') (hW : W = W')
    (ha : ∀ x : V, (algebraMap V W x : L) = algebraMap K L x)
    (ha' : ∀ x : V', (algebraMap V' W' x : L) = algebraMap K L x) :
    (IsLocalRing.maximalIdeal W).ramificationIdx V =
      (IsLocalRing.maximalIdeal W').ramificationIdx V' := by
  subst V' W'
  have h : a = a' := Algebra.algebra_ext _ _ fun x =>
    Subtype.ext ((ha x).trans (ha' x).symm)
  subst a'
  rfl

/--
The ramification index computed from exponential value groups agrees with the
canonical ramification index of a finite complete-DVF extension when the two
presentations use the same valuation subrings.

This comparison only needs the valued-extension data and the equality of the
underlying valuation rings; it is independent of tameness, Henselianity, and
residue-field separability.
-/
theorem exponentialRamificationIndex_eq_ramificationIndex_of_valuationSubrings_eq
    {K : Type u} {L : Type w} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L]
    {base : CompleteDVF.{u, v} K} {target : CompleteDVF.{w, x} L}
    [base.valuation.HasExtension target.valuation]
    (vK : LubinTate.Valuations.ExponentialValuation K)
    (vL : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, vL (algebraMap K L a) = vK a)
    (hV : LubinTate.Valuations.exponentialValuationSubringAsValuationSubring vK =
      base.valuation.valuationSubring)
    (hW : LubinTate.Valuations.exponentialValuationSubringAsValuationSubring vL =
      target.valuation.valuationSubring) :
    exponentialRamificationIndex vK vL =
      ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
        base.toDVF target.toDVF := by
  have hVSub : LubinTate.Valuations.exponentialValuationSubring vK =
      base.valuation.valuationSubring.toSubring :=
    congrArg ValuationSubring.toSubring hV
  have hWSub : LubinTate.Valuations.exponentialValuationSubring vL =
      target.valuation.valuationSubring.toSubring :=
    congrArg ValuationSubring.toSubring hW
  let : IsDiscreteValuationRing (LubinTate.Valuations.exponentialValuationSubring vK) := by
    rw [hVSub]
    exact base.valuationSubring_isDiscreteValuationRing
  let : IsDiscreteValuationRing (LubinTate.Valuations.exponentialValuationSubring vL) := by
    rw [hWSub]
    exact target.valuationSubring_isDiscreteValuationRing
  have hvdisc : LubinTate.Valuations.DiscreteExponentialValuation vK :=
    discreteExponentialValuation_of_isDiscreteValuationRing vK
  rw [exponentialRamificationIndex_eq_ideal_ramificationIdx vK vL hExt hvdisc]
  let := (exponentialValuationRingMap vK vL hExt).toAlgebra
  let : IsLocalRing target.valuation.valuationSubring.toSubring :=
    inferInstanceAs (IsLocalRing target.valuationSubring)
  let : Algebra base.valuation.valuationSubring.toSubring
      target.valuation.valuationSubring.toSubring :=
    inferInstanceAs (Algebra base.valuationSubring target.valuationSubring)
  exact ramificationIdx_congr hVSub hWSub (fun _ => rfl) (fun _ => rfl)

end RamificationTheory

end
