/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundCopies
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Adele.BaseChange
public import Nyll.ClassFieldTheory.Theorems.ConductorsAndRayClassFields.RayLocalHigherUnitMembership
public import Nyll.ValuedFieldTheory.LocalField.NormUnits
import Nyll.ValuedFieldTheory.Valuation.ValuedAdicComplete

/-! # From the trace bound to local norms on a number field

At each finite place a bound on an integral trace detects a single
extension place whose norm group contains all the prescribed units. -/

@[expose] public section

open IsLocalRing IsDedekindDomain
open scoped NumberField TensorProduct

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {K : Type*} [Field K] [NumberField K]
    (L : Type*) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (v : HeightOneSpectrum (𝓞 K))

local notation "E" => v.adicCompletion K
local notation "R" => v.adicCompletionIntegers K
local notation "I" => {w : HeightOneSpectrum (𝓞 L) // finitePlaceBelow (K := K) w = v}

/-- The completed base change of a number field as an algebra over the
base completion, using the canonical extension maps on all factors. -/
noncomputable def numberPlaceTensorEquiv :
    let _ : ∀ w : I, Algebra E (w.val.adicCompletion L) :=
      fun w => (finitePlaceAdicCompletionMap K L v w).toAlgebra
    E ⊗[K] L ≃ₐ[E] ∀ w : I, w.val.adicCompletion L := by
  intro alg
  refine AlgEquiv.ofCommutes (finitePlaceTensorRingEquivAboveAdic (K := K) (L := L) v) ?_
  intro x
  funext w
  change finitePlaceTensorRingEquivAboveAdic (K := K) (L := L) v (x ⊗ₜ[K] 1) w =
    finitePlaceAdicCompletionMap K L v w x
  rw [finitePlaceTensorRingEquivAboveAdic_tmul, map_one, mul_one]

variable {A D B : Type*} [CommRing A] [CommRing D] [CommRing B]
    [Algebra D B] [Module.Free D B] [Module.Finite D B]
    [Algebra A D] [Algebra A B] [IsScalarTower A D B]
    [Algebra A (v.adicCompletionIntegers K)] [Algebra A (v.adicCompletion K)]
    [IsScalarTower A (v.adicCompletionIntegers K) (v.adicCompletion K)]
    [Algebra D (v.adicCompletion K)] [IsScalarTower A D (v.adicCompletion K)]

/-- An integral trace witness on a chart gives the local norm condition
for a product of copies at the given finite place. -/
theorem exists_numberPlace_norm_of_integral_trace_pow_pi {ι : Type*} [Finite ι]
    (e : E ⊗[D] B ≃ₐ[E] (ι → E ⊗[K] L))
    (f : A) {N : ℕ} (b : B) (hb : IsIntegral A b)
    (ht : Algebra.trace D B b = algebraMap A D (f ^ N))
    {n : ℕ} (hn : algebraMap A R f ∉ maximalIdeal R ^ (n + 1)) :
    ∃ w : I,
      let _ : Algebra E (w.val.adicCompletion L) :=
        (finitePlaceAdicCompletionMap K L v w).toAlgebra
      ClassFieldTheory.rayLocalHigherUnitGroup v (2 * (n * N) + 1) ≤
        (LocalFieldTheory.normUnits E (w.val.adicCompletion L)).range := by
  let : ∀ w : I, Algebra E (w.val.adicCompletion L) :=
    fun w => (finitePlaceAdicCompletionMap K L v w).toAlgebra
  have : Finite I := (finite_finitePlaceBelow_fibre (L := L) v).to_subtype
  have : ∀ w : I, FiniteDimensional E (w.val.adicCompletion L) :=
    finitePlaceAdicCompletionMap_moduleFinite K L v
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : ∀ w : I, Algebra.IsSeparable E (w.val.adicCompletion L) := fun w => by
    have : Algebra.IsIntegral E (w.val.adicCompletion L) := Algebra.IsIntegral.of_finite _ _
    exact Algebra.IsSeparable.of_integral _ _
  have : IsAdicComplete (maximalIdeal R) R :=
    ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdicComplete (K := E)
  obtain ⟨w, hw⟩ := exists_factor_norm_of_integral_trace_pow_pi R E
    (fun w : I => w.val.adicCompletion L)
    e (numberPlaceTensorEquiv L v) f b hb ht hn
  refine ⟨w, ?_⟩
  intro alg x hx
  obtain ⟨u, rfl, hu⟩ := (ClassFieldTheory.mem_rayLocalHigherUnitGroup_iff v _ x).mp hx
  exact hw u hu

/-- An integral trace witness on a chart gives the local norm condition
at the specified finite place of the number field. -/
theorem exists_numberPlace_norm_of_integral_trace_pow
    (e : E ⊗[D] B ≃ₐ[E] E ⊗[K] L)
    (f : A) {N : ℕ} (b : B) (hb : IsIntegral A b)
    (ht : Algebra.trace D B b = algebraMap A D (f ^ N))
    {n : ℕ} (hn : algebraMap A R f ∉ maximalIdeal R ^ (n + 1)) :
    ∃ w : I,
      let _ : Algebra E (w.val.adicCompletion L) :=
        (finitePlaceAdicCompletionMap K L v w).toAlgebra
      ClassFieldTheory.rayLocalHigherUnitGroup v (2 * (n * N) + 1) ≤
        (LocalFieldTheory.normUnits E (w.val.adicCompletion L)).range :=
  exists_numberPlace_norm_of_integral_trace_pow_pi L v
    (e.trans (AlgEquiv.funUnique E Unit (E ⊗[K] L)).symm) f b hb ht hn

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
