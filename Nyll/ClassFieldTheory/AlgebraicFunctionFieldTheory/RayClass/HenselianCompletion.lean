/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Completion.PrimePowerDescent
public import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Nyll.SchemeTheory.FunctionFields.MathlibFieldTheoryRatFuncImperfectionDegree

/-! # Algebraic and separable closure in a function-field completion

A uniformizer is a p-basis element even in each finite subextension of
the completion. The inseparable exponent over the relative separable
closure would decrease by one by expanding in that basis. -/

public section

open AlgebraicCurve

namespace FunctionField.RayClass

private theorem separable_of_imperfection_one
    {K E : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    (p : ℕ) [Fact p.Prime] [CharP K p] [CharP E p]
    (hp : Module.finrank (frobenius E p).fieldRange E = p)
    (t : K) (ht : ∀ a : E, a ^ p ≠ algebraMap K E t) (x : E) :
    IsSeparable K x := by
  let S := separableClosure K E
  have : CharP S p := (Algebra.charP_iff K S p).mp inferInstance
  have power (a : E) : a ^ p ^ IsPurelyInseparable.exponent S E ∈ S := by
    obtain ⟨b, hb⟩ := IsPurelyInseparable.exponent_def' S p a
    exact hb ▸ b.property
  apply mem_separableClosure_iff.mp
  have he : IsPurelyInseparable.exponent S E = 0 := by
    cases h : IsPurelyInseparable.exponent S E with
    | zero => rfl
    | succ n =>
      obtain ⟨a, ha⟩ := IsPurelyInseparable.exponent_min' p (Nat.lt_of_lt_of_eq
        (Nat.lt_succ_self n) h.symm)
      exfalso
      apply ha
      suffices a ^ p ^ n ∈ S from ⟨⟨_, this⟩, rfl⟩
      obtain ⟨c, hc⟩ := pDigits_exists_of_finrank_eq p hp ht a
      rw [hc, sum_pow_char_pow]
      refine S.sum_mem fun i _ => ?_
      rw [mul_pow]
      apply S.mul_mem
      · rw [← pow_mul, ← pow_succ', ← h]
        exact power (c i)
      · exact pow_mem (pow_mem (S.algebraMap_mem t) i.val) (p ^ n)
  simpa only [he, pow_zero, pow_one] using power x

private theorem separable_of_no_root
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hp : Module.finrank (frobenius K p).fieldRange K = p)
    (t : K) (ht : ∀ a : L, a ^ p ≠ algebraMap K L t)
    {x : L} (hx : IsAlgebraic K x) : IsSeparable K x := by
  let E := IntermediateField.adjoin K {x}
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have : CharP E p := (Algebra.charP_iff K E p).mp inferInstance
  have hE := (finrank_fieldRange_frobenius_eq_of_finiteDimensional K E p).trans hp
  have he (a : E) : a ^ p ≠ algebraMap K E t := by
    intro ha
    apply ht (E.val a)
    rw [← map_pow, ha, E.val.commutes]
  exact (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).mp
    (show Algebra.IsSeparable K E from ⟨separable_of_imperfection_one p hE t he⟩)

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

private theorem no_root_of_order_one (v : Place k K)
    (p : ℕ) [Fact p.Prime] [CharP K p] {t : K} (ht : v.ord t = 1)
    (a : v.adicCompletion) : a ^ p ≠ algebraMap K v.adicCompletion t := by
  intro ha
  obtain ⟨b, hb⟩ := exists_pow_eq_of_completion_pow_eq v p t a ha
  have hpow : (p : ℤ) * v.ord b = 1 := by
    rw [← v.ord_zpow, zpow_natCast, hb, ht]
  have : p = 1 := Int.ofNat_inj.mp (Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) hpow)
  exact (Fact.out : p.Prime).ne_one this

/-- Every algebraic element of a completion of a global function field
is separable. This applies also when the element is obtained by a norm
along an inseparable field extension. -/
theorem isSeparable_of_completion_isAlgebraic
    (v : Place k K) {x : v.adicCompletion} (hx : IsAlgebraic K x) : IsSeparable K x := by
  let p := ringChar k
  have : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  have : CharP K p := (Algebra.charP_iff k K p).mp inferInstance
  have : CharP (RatFunc k) p := (Algebra.charP_iff k (RatFunc k) p).mp inferInstance
  have hp := (finrank_fieldRange_frobenius_eq_of_finiteDimensional (RatFunc k) K p).trans
    (RatFunc.finrank_fieldRange_frobenius k p)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  exact separable_of_no_root p hp (π : K)
    (no_root_of_order_one v p (v.ord_coe_irreducible hπ)) hx

end FunctionField.RayClass
