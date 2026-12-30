/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Valuation.Henselian.TraceNormDepth
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Localization.NormTrace

/-! # Principal unit norms in finite separable extensions of a Henselian DVR

Localization identifies the integral norm and the field norm. For a product
of extensions, an integral element with a sufficiently shallow sum of traces
selects one factor that realizes all the required principal units.
-/

public section

namespace ValuationTheory

open IsLocalRing
open scoped nonZeroDivisors

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

section FieldExtension

variable (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra R L] [IsScalarTower R K L]
    {S : Type*} [CommRing S] [Algebra R S] [Algebra S L]
    [IsScalarTower R S L] [IsIntegralClosure S R L]

/-- Field trace restricted to any model of the integral closure of a DVR. -/
theorem map_trace_integralClosure (b : S) :
    algebraMap R K (Algebra.trace R S b) = Algebra.trace K L (algebraMap S L b) := by
  have : Module.IsTorsionFree R L := .trans_faithfulSMul R K L
  have := IsIntegralClosure.module_free R K L S
  have := IsIntegralClosure.finite R K L S
  have := IsIntegralClosure.isLocalization R K L S
  exact (Algebra.trace_localization R R⁰ b).symm

variable [HenselianRing R (maximalIdeal R)]

/-- The field-norm image contains the principal units of depth `2n + 1`
whenever an integral trace is nonzero modulo the `(n + 1)`-st power. -/
theorem exists_field_norm_of_trace_notMem (b : S) {n : ℕ}
    (h : Algebra.trace R S b ∉ maximalIdeal R ^ (n + 1))
    (u : Rˣ) (hu : (u : R) - 1 ∈ maximalIdeal R ^ (2 * n + 1)) :
    ∃ v : Lˣ, Units.map (Algebra.norm K) v = Units.map (algebraMap R K) u := by
  have : Module.IsTorsionFree R L := .trans_faithfulSMul R K L
  have := IsIntegralClosure.module_free R K L S
  have := IsIntegralClosure.finite R K L S
  have := IsIntegralClosure.isLocalization R K L S
  obtain ⟨v, _, hv⟩ := exists_unit_norm_of_trace_notMem b h u hu
  refine ⟨Units.map (algebraMap S L) v, Units.ext ?_⟩
  change Algebra.norm K (algebraMap S L v) = algebraMap R K u
  rw [Algebra.norm_localization R R⁰]
  exact congrArg (algebraMap R K) (congrArg Units.val hv)

end FieldExtension

section Product

variable {ι : Type*} [Fintype ι] (L : ι → Type*) [∀ i, Field (L i)]
    [∀ i, Algebra K (L i)] [∀ i, FiniteDimensional K (L i)]
    [∀ i, Algebra.IsSeparable K (L i)] [∀ i, Algebra R (L i)]
    [∀ i, IsScalarTower R K (L i)]

variable [HenselianRing R (maximalIdeal R)]

/-- One factor works simultaneously for every deep principal unit. -/
theorem exists_factor_field_norm_of_sum_trace_notMem
    (b : ∀ i, integralClosure R (L i)) {n : ℕ}
    (h : (∑ i, Algebra.trace R (integralClosure R (L i)) (b i)) ∉
      maximalIdeal R ^ (n + 1)) :
    ∃ i, ∀ u : Rˣ, (u : R) - 1 ∈ maximalIdeal R ^ (2 * n + 1) →
      ∃ v : (L i)ˣ, Units.map (Algebra.norm K) v = Units.map (algebraMap R K) u := by
  have h' : ¬ ∀ i, Algebra.trace R (integralClosure R (L i)) (b i) ∈
      maximalIdeal R ^ (n + 1) := fun ha => h (Ideal.sum_mem _ fun i _ => ha i)
  obtain ⟨i, hi⟩ := not_forall.mp h'
  exact ⟨i, exists_field_norm_of_trace_notMem R K (L i) (b i) hi⟩

/-- The factor criterion in terms of the sum of the field traces themselves. -/
theorem exists_factor_field_norm_of_integral_trace_sum (b : ∀ i, L i)
    (hb : ∀ i, IsIntegral R (b i)) {a : R}
    (ha : algebraMap R K a = ∑ i, Algebra.trace K (L i) (b i))
    {n : ℕ} (hn : a ∉ maximalIdeal R ^ (n + 1)) :
    ∃ i, ∀ u : Rˣ, (u : R) - 1 ∈ maximalIdeal R ^ (2 * n + 1) →
      ∃ v : (L i)ˣ, Units.map (Algebra.norm K) v = Units.map (algebraMap R K) u := by
  let c : ∀ i, integralClosure R (L i) := fun i => ⟨b i, hb i⟩
  apply exists_factor_field_norm_of_sum_trace_notMem R K L c
  have he : (∑ i, Algebra.trace R (integralClosure R (L i)) (c i)) = a := by
    apply IsFractionRing.injective R K
    rw [map_sum, ha]
    exact Finset.sum_congr rfl fun i _ => map_trace_integralClosure R K (L i) (c i)
  rwa [he]

end Product

end ValuationTheory
