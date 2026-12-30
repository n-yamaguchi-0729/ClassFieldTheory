/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Valuation.Henselian.TraceNorm
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Trace depth and principal units in the image of the norm

If the trace ideal contains the `n`-th power of the maximal ideal, the
norm contains the principal units of depth `2n + 1`. For a DVR the trace
of a single element can certify the required bound.
-/

public section

namespace ValuationTheory

open IsLocalRing

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Free R S] [Module.Finite R S]

/-- A principal power bound on the trace ideal gives a uniform lifting
bound for the norm of units. -/
theorem exists_unit_norm_of_pow_le_trace_range {I : Ideal R} [I.IsPrincipal]
    [HenselianRing R I] {n : ℕ} (h : I ^ n ≤ LinearMap.range (Algebra.trace R S))
    (u : Rˣ) (hu : (u : R) - 1 ∈ I ^ (2 * n + 1)) :
    ∃ v : Sˣ, (v : S) - 1 ∈ I.map (algebraMap R S) ∧ Units.map (Algebra.norm R) v = u := by
  obtain ⟨b, hb⟩ := h (Ideal.pow_mem_pow (Submodule.IsPrincipal.generator_mem I) n)
  apply exists_unit_norm_of_sub_one_mem_trace_sq (I := I) b u
  rwa [hb, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, Ideal.span_singleton_generator,
    ← pow_mul, ← pow_succ, Nat.mul_comm n 2]

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- In a DVR, an element of `J` of order at most `n` certifies that
the entire `n`-th power of the maximal ideal lies in `J`. -/
theorem pow_maximalIdeal_le_of_notMem_succ {J : Ideal R} {x : R} {n : ℕ}
    (hx : x ∈ J) (hn : x ∉ maximalIdeal R ^ (n + 1)) :
    maximalIdeal R ^ n ≤ J := by
  have hJ : J ≠ ⊥ := fun he => hn (he.le.trans bot_le hx)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJ hπ
  rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq] at hm
  rw [hm] at hx ⊢
  exact Ideal.pow_le_pow_right (le_of_not_gt fun h => hn (Ideal.pow_le_pow_right h hx))

omit [Module.Free R S] [Module.Finite R S] in
theorem pow_maximalIdeal_le_trace_range_of_notMem (b : S) {n : ℕ}
    (h : Algebra.trace R S b ∉ maximalIdeal R ^ (n + 1)) :
    maximalIdeal R ^ n ≤ LinearMap.range (Algebra.trace R S) :=
  pow_maximalIdeal_le_of_notMem_succ (LinearMap.mem_range_self _ b) h

/-- A single trace nonzero modulo the next power gives a principal-unit
norm bound for a finite free algebra over a Henselian DVR. -/
theorem exists_unit_norm_of_trace_notMem [HenselianRing R (maximalIdeal R)]
    (b : S) {n : ℕ} (h : Algebra.trace R S b ∉ maximalIdeal R ^ (n + 1))
    (u : Rˣ) (hu : (u : R) - 1 ∈ maximalIdeal R ^ (2 * n + 1)) :
    ∃ v : Sˣ, (v : S) - 1 ∈ (maximalIdeal R).map (algebraMap R S) ∧
      Units.map (Algebra.norm R) v = u :=
  exists_unit_norm_of_pow_le_trace_range (pow_maximalIdeal_le_trace_range_of_notMem b h) u hu

end ValuationTheory
