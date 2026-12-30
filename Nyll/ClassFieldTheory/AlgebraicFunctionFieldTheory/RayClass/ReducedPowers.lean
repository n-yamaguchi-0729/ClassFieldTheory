/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.Basic
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Completion.NormOpen
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ResidueUnits
import Nyll.ValuedFieldTheory.Valuation.Completion.AdicCompletion
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.Curve
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.CharP.Lemmas

/-! # Powers on the units of a function field completion -/

public section

open AlgebraicCurve LocalFieldTheory
open scoped AlgebraicCurve.Place ValuativeRel

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    (v : Place k K) {x : v.adicCompletionˣ}

/-- The residue-field exponent takes any local unit to a principal unit. -/
theorem pow_residue_card_sub_one_mem (hx : x ∈ localHigherUnitGroup v 0) :
    x ^ (Nat.card k ^ v.deg - 1) ∈ localHigherUnitGroup v 1 := by
  let : ValuativeRel v.adicCompletion := placeCompletionValuativeRel v
  have := placeCompletion_isNonarchimedeanLocalField v
  let eO : 𝒪[v.adicCompletion] ≃+* v.adicCompletionIntegers :=
    RingEquiv.subringCongr (IdeleGroup.completionInteger_eq v)
  let e0 : v.ResidueField ≃+* IsLocalRing.ResidueField v.adicCompletionIntegers :=
    IsDedekindDomain.HeightOneSpectrum.ResidueFieldEquivCompletionResidueField
      K v.heightOneSpectrum
  let e : v.ResidueField ≃+* 𝓀[v.adicCompletion] :=
    e0.trans (IsLocalRing.ResidueField.mapEquiv eO.symm)
  have hres : Nat.card 𝓀[v.adicCompletion] = Nat.card k ^ v.deg := by
    have : IsCurveOver k K := isCurveOver k K
    have := IsCurveOver.finiteResidue v
    exact (Nat.card_congr e.symm.toEquiv).trans
      (Module.natCard_eq_pow_finrank (K := k) (V := v.ResidueField))
  obtain ⟨y, _, rfl⟩ := hx
  refine ⟨y ^ (Nat.card k ^ v.deg - 1), ?_, map_pow _ _ _⟩
  change y ^ (Nat.card k ^ v.deg - 1) ∈ principalUnits v.adicCompletion 1
  rw [← integerUnitsToResidueUnits_eq_one_iff_mem_principalUnits_one, map_pow]
  apply (residueUnitsConcreteEquiv _).injective
  rw [map_pow, map_one, ← hres, ← Nat.card_units]
  exact pow_card_eq_one'

omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K] in
/-- In equal characteristic, powering by the characteristic repeatedly
takes the first principal units arbitrarily far down the unit filtration. -/
theorem pow_char_mem (hx : x ∈ localHigherUnitGroup v 1) (n : ℕ) :
    x ^ ringChar k ^ n ∈ localHigherUnitGroup v n := by
  let : ValuativeRel v.adicCompletion := placeCompletionValuativeRel v
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have : CharP K (ringChar k) := (Algebra.charP_iff k K _).mp inferInstance
  have : CharP v.adicCompletion (ringChar k) :=
    (Algebra.charP_iff K v.adicCompletion _).mp inferInstance
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y ^ ringChar k ^ n, ?_, map_pow _ _ _⟩
  change y ∈ principalUnits v.adicCompletion 1 at hy
  change y ^ ringChar k ^ n ∈ principalUnits v.adicCompletion n
  rw [mem_principalUnits_iff, pow_one] at hy
  have hm := Ideal.pow_mem_pow hy (ringChar k ^ n)
  rw [sub_pow_char_pow, one_pow] at hm
  rw [mem_principalUnits_iff, Units.val_pow_eq_pow_val]
  exact Ideal.pow_le_pow_right (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (CharP.prime_ringChar k).two_le n)) hm

/-- The residual exponent is prime to the characteristic, without a
full-constant-field assumption. -/
theorem coprime_residue_card_sub_one :
    (Nat.card k ^ v.deg - 1).Coprime (ringChar k) := by
  have : IsCurveOver k K := isCurveOver k K
  have := IsCurveOver.finiteResidue v
  have h : 0 < v.deg := Module.finrank_pos
  let := Fintype.ofFinite k
  obtain ⟨d, _, hd⟩ := FiniteField.card k (ringChar k)
  have he : (Nat.card k ^ v.deg - 1).Coprime (Nat.card k ^ v.deg) :=
    (Nat.coprime_self_sub_left (Nat.one_le_pow _ _ Nat.card_pos)).mpr (Nat.coprime_one_left _)
  apply he.coprime_dvd_right
  rw [Nat.card_eq_fintype_card, hd, ← pow_mul]
  exact dvd_pow_self _ (Nat.mul_pos d.pos h).ne'

end FunctionField.RayClass
