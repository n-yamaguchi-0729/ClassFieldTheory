/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Valuation.Henselian.TraceNormField
public import Nyll.ValuedFieldTheory.Valuation.Completion.FiniteProductNormTrace
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Pi

/-! # Principal unit bounds from a decomposed finite algebra

The trace can be tested before passage to a product of separable extensions
of the local field. In the base change criterion the finite free algebra is
allowed to live over a localization, while the element in it is required
to be integral over the original ring.
-/

public section

namespace ValuationTheory

open IsLocalRing
open scoped TensorProduct

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianRing R (maximalIdeal R)]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {ι : Type*} [Finite ι] (L : ι → Type*) [∀ i, Field (L i)]
    [∀ i, Algebra K (L i)] [∀ i, FiniteDimensional K (L i)]
    [∀ i, Algebra.IsSeparable K (L i)] [∀ i, Algebra R (L i)]
    [∀ i, IsScalarTower R K (L i)]

/-- A single integral test element in a split product algebra picks
a factor whose norm realizes all units of the specified depth. -/
theorem exists_factor_norm_of_trace_decomposition {B : Type*} [CommRing B]
    [Algebra K B] [Algebra R B] [IsScalarTower R K B] (e : B ≃ₐ[K] ∀ i, L i)
    (b : B) (hb : IsIntegral R b) {a : R}
    (ha : algebraMap R K a = Algebra.trace K B b) {n : ℕ}
    (hn : a ∉ maximalIdeal R ^ (n + 1)) :
    ∃ i, ∀ u : Rˣ, (u : R) - 1 ∈ maximalIdeal R ^ (2 * n + 1) →
      ∃ v : (L i)ˣ, Units.map (Algebra.norm K) v = Units.map (algebraMap R K) u := by
  let := Fintype.ofFinite ι
  refine exists_factor_field_norm_of_integral_trace_sum R K L (e b) ?_ ?_ hn
  · intro i
    exact hb.map ((Pi.evalAlgHom K L i).comp e.toAlgHom)
  · rw [ha, ← Algebra.trace_eq_of_algEquiv e, Completion.algebra_trace_pi_apply]

section BaseChange

variable {A D B : Type*} [CommRing A] [CommRing D] [CommRing B]
    [Algebra A R] [Algebra A K] [IsScalarTower A R K]
    [Algebra A D] [Algebra D K] [IsScalarTower A D K]
    [Algebra D B] [Algebra A B] [IsScalarTower A D B]

omit [IsDomain R] [IsDiscreteValuationRing R] [HenselianRing R (maximalIdeal R)]
    [IsFractionRing R K] in
/-- An integral element stays integral after extending scalars on the
generic fibre, even if the intermediate ring does not map to the DVR. -/
theorem isIntegral_tmul_of_scalar_tower (b : B) (hb : IsIntegral A b) :
    IsIntegral R (1 ⊗ₜ[D] b : K ⊗[D] B) := by
  refine IsIntegral.map_of_comp_eq (algebraMap A R)
    (Algebra.TensorProduct.includeRight (R := D) (A := K) (B := B)).toRingHom ?_ hb
  rw [IsScalarTower.algebraMap_eq R K (K ⊗[D] B), RingHom.comp_assoc,
    ← IsScalarTower.algebraMap_eq A R K,
    IsScalarTower.algebraMap_eq A D K, IsScalarTower.algebraMap_eq A D B,
    ← RingHom.comp_assoc, ← RingHom.comp_assoc,
    ← Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap]
  rfl

/-- A trace computed before extension to the fraction field controls the
principal units for one of the resulting field factors. -/
theorem exists_factor_norm_of_baseChange_trace [Module.Free D B] [Module.Finite D B]
    (e : K ⊗[D] B ≃ₐ[K] ∀ i, L i) (b : B) (hb : IsIntegral A b) {a : R}
    (ha : algebraMap R K a = algebraMap D K (Algebra.trace D B b)) {n : ℕ}
    (hn : a ∉ maximalIdeal R ^ (n + 1)) :
    ∃ i, ∀ u : Rˣ, (u : R) - 1 ∈ maximalIdeal R ^ (2 * n + 1) →
      ∃ v : (L i)ˣ, Units.map (Algebra.norm K) v = Units.map (algebraMap R K) u := by
  refine exists_factor_norm_of_trace_decomposition R K L e (1 ⊗ₜ[D] b)
    (isIntegral_tmul_of_scalar_tower R K b hb) ?_ hn
  rw [Algebra.trace_apply, ← Algebra.baseChange_lmul, LinearMap.trace_baseChange]
  exact ha

end BaseChange

end ValuationTheory
