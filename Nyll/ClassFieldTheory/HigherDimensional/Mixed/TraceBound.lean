/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.Ramification.Trace.FiniteFreeDiscriminant
public import Nyll.ValuedFieldTheory.Valuation.Henselian.TraceNormProduct
public import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! # Uniform trace bounds on an affine chart

For a nonzero finite free étale algebra on a principal open, clearing
the denominators of a trace-one element gives an integral element whose
trace is a fixed power of the defining equation. This power is chosen
before the chart is tested on any discrete valuation ring.
-/

public section

open IsLocalRing ValuationTheory
open scoped TensorProduct

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable (A D B : Type*) [CommRing A] [CommRing D] [CommRing B] [Algebra D B]
    [Module.Free D B] [Module.Finite D B] [Algebra.FormallyUnramified D B] [Nontrivial B]

/-- Surjectivity of the trace pairing applied to a basis coordinate. -/
theorem exists_trace_one_of_finite_free_unramified :
    ∃ b : B, Algebra.trace D B b = 1 := by
  let E := Module.Free.chooseBasis D B
  obtain ⟨i⟩ := E.index_nonempty
  obtain ⟨b, hb⟩ := EtaleFundamentalGroups.traceForm_surjective_of_formallyUnramified
    E inferInstance (E.coord i)
  refine ⟨b * E i, ?_⟩
  rw [← Algebra.traceForm_apply, hb, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same]

variable [Algebra A D] [Algebra A B] [IsScalarTower A D B]

/-- Clear the denominators of a trace-one element in the finite algebra.
Its trace is a power of the equation of the complement. -/
theorem exists_integral_trace_pow (f : A) [IsLocalization.Away f D] :
    ∃ (N : ℕ) (b : B), IsIntegral A b ∧
      Algebra.trace D B b = algebraMap A D (f ^ N) := by
  obtain ⟨a, ha⟩ := exists_trace_one_of_finite_free_unramified D B
  obtain ⟨⟨_, N, rfl⟩, h⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Submonoid.powers f) a (Algebra.IsIntegral.isIntegral (R := D) a)
  refine ⟨N, _, h, ?_⟩
  rw [Submonoid.smul_def, LinearMap.map_smul_of_tower, ha, Algebra.smul_def, mul_one]

/-- A valuation upper bound persists under raising the equation to a fixed power. -/
theorem pow_notMem_maximalIdeal_mul_succ {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {x : R} {n : ℕ} (hx : x ∉ maximalIdeal R ^ (n + 1))
    (N : ℕ) : x ^ N ∉ maximalIdeal R ^ (n * N + 1) := by
  intro h
  have he : maximalIdeal R ^ n ≤ Ideal.span {x} :=
    pow_maximalIdeal_le_of_notMem_succ (Ideal.subset_span (Set.mem_singleton x)) hx
  have hh : maximalIdeal R ^ (n * N) ≤ Ideal.span {x ^ N} := by
    rw [pow_mul, ← Ideal.span_singleton_pow]
    exact pow_le_pow_left he N
  exact (Ideal.pow_succ_lt_pow (IsDiscreteValuationRing.not_a_field R) (n * N)).not_ge
    (hh.trans ((Ideal.span_singleton_le_iff_mem _).mpr h))

section Test

variable {A D B}
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianRing R (maximalIdeal R)]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra A R] [Algebra A K] [IsScalarTower A R K]
    [Algebra D K] [IsScalarTower A D K]
    {ι : Type*} [Finite ι] (L : ι → Type*) [∀ i, Field (L i)]
    [∀ i, Algebra K (L i)] [∀ i, FiniteDimensional K (L i)]
    [∀ i, Algebra.IsSeparable K (L i)] [∀ i, Algebra R (L i)]
    [∀ i, IsScalarTower R K (L i)]

omit [Algebra.FormallyUnramified D B] [Nontrivial B] in
/-- Test a fixed trace witness on any Henselian trait meeting the open
generically. The resulting factor works for all units at the indicated depth. -/
theorem exists_factor_norm_of_integral_trace_pow
    (e : K ⊗[D] B ≃ₐ[K] ∀ i, L i) (f : A) {N : ℕ} (b : B) (hb : IsIntegral A b)
    (ht : Algebra.trace D B b = algebraMap A D (f ^ N))
    {n : ℕ} (hn : algebraMap A R f ∉ maximalIdeal R ^ (n + 1)) :
    ∃ i, ∀ u : Rˣ, (u : R) - 1 ∈ maximalIdeal R ^ (2 * (n * N) + 1) →
      ∃ v : (L i)ˣ, Units.map (Algebra.norm K) v = Units.map (algebraMap R K) u := by
  refine exists_factor_norm_of_baseChange_trace R K L e b hb ?_
    (pow_notMem_maximalIdeal_mul_succ hn N)
  rw [ht, ← map_pow, ← IsScalarTower.algebraMap_apply A R K,
    ← IsScalarTower.algebraMap_apply A D K]

end Test

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
