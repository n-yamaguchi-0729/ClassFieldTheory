/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundCopies
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Completion.Separable
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Extension.Norm
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.Basic
import Nyll.ValuedFieldTheory.Valuation.ValuedAdicComplete

/-! # From the trace bound to local norms on a function field

Split the generic algebra after completion into the product over the
whole fibre of a place. A trace bound singles out a factor whose field
norm contains the prescribed higher units. The selected place is the
same for every element of this group. -/

public section

open AlgebraicCurve IsLocalRing
open scoped TensorProduct WithZero AlgebraicCurve.Place
open scoped AlgebraicCurves.FunctionFields.Proofs.CompletionTraceSum_of_isSeparable

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Higher units on a function field are the completed integral units
congruent to one modulo the corresponding power of the maximal ideal. -/
theorem mem_functionLocalHigherUnitGroup_iff (v : Place k K) (n : ℕ)
    (x : v.adicCompletionˣ) :
    x ∈ localHigherUnitGroup v n ↔ ∃ u : v.adicCompletionIntegersˣ,
      (u : v.adicCompletionIntegers) - 1 ∈ maximalIdeal v.adicCompletionIntegers ^ n ∧
      Units.map (algebraMap v.adicCompletionIntegers v.adicCompletion) u = x := by
  let : ValuativeRel v.adicCompletion := FunctionField.placeCompletionValuativeRel v
  let ν := (Valued.v : Valuation v.adicCompletion ℤᵐ⁰)
  have : ν.Compatible := Valuation.Compatible.ofValuation ν
  have he : (ValuativeRel.valuation v.adicCompletion).valuationSubring =
      v.adicCompletionIntegers := by
    ext y
    exact (ValuativeRel.isEquiv (ValuativeRel.valuation v.adicCompletion) ν).le_one_iff_le_one
  let P (R : ValuationSubring v.adicCompletion) :=
    ∃ u : Rˣ, (u : R) - 1 ∈ maximalIdeal R ^ n ∧ Units.map (algebraMap R v.adicCompletion) u = x
  change x ∈ localHigherUnitGroup v n ↔ P v.adicCompletionIntegers
  rw [← he]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, (LocalFieldTheory.mem_principalUnits_iff _ u n).mp hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, (LocalFieldTheory.mem_principalUnits_iff _ u n).mpr hu, rfl⟩

variable (L : Type*) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [HasPrincipalDivisors k K] [HasPrincipalDivisors k L] (v : Place k K)

local notation "E" => v.adicCompletion
local notation "R" => v.adicCompletionIntegers

omit [HasPrincipalDivisors k K] in
private theorem localNormOver_fiber (w : v.fiber L) :
    FunctionField.IdeleGroup.localNormOver v w.val (Place.mem_fiber.mp w.property) =
      Units.map (Algebra.norm E (S := w.val.adicCompletion)) := by
  obtain ⟨w, hw⟩ := w
  obtain rfl := (Place.mem_fiber.mp hw : w.restrict K = v)
  rfl

variable {A D B : Type*} [CommRing A] [CommRing D] [CommRing B]
    [Algebra D B] [Module.Free D B] [Module.Finite D B]
    [Algebra A D] [Algebra A B] [IsScalarTower A D B]
    [Algebra A v.adicCompletionIntegers] [Algebra A v.adicCompletion]
    [IsScalarTower A v.adicCompletionIntegers v.adicCompletion]
    [Algebra D v.adicCompletion] [IsScalarTower A D v.adicCompletion]

/-- An integral trace witness on a chart gives the local norm condition
for a product of copies at the given place. -/
theorem exists_functionPlace_norm_of_integral_trace_pow_pi {ι : Type*} [Finite ι]
    (e : E ⊗[D] B ≃ₐ[E] (ι → E ⊗[K] L))
    (f : A) {N : ℕ} (b : B) (hb : IsIntegral A b)
    (ht : Algebra.trace D B b = algebraMap A D (f ^ N))
    {n : ℕ} (hn : algebraMap A R f ∉ maximalIdeal R ^ (n + 1)) :
    ∃ w : Place k L, ∃ hw : w.restrict K = v,
      localHigherUnitGroup v (2 * (n * N) + 1) ≤
        (FunctionField.IdeleGroup.localNormOver v w hw).range := by
  have : IsAdicComplete (maximalIdeal R) R :=
    ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdicComplete (K := E)
  have : ∀ w : v.fiber L, Algebra.IsSeparable E w.val.adicCompletion :=
    Place.isSeparable_fiberCompletion v
  obtain ⟨w, hw⟩ := exists_factor_norm_of_integral_trace_pow_pi R E
    (fun w : v.fiber L => w.val.adicCompletion)
    e (completionTensorEquiv (L := L) v) f b hb ht hn
  refine ⟨w.val, Place.mem_fiber.mp w.property, ?_⟩
  rw [localNormOver_fiber L v w]
  intro x hx
  obtain ⟨u, hu, rfl⟩ := (mem_functionLocalHigherUnitGroup_iff v _ x).mp hx
  exact hw u hu

/-- An integral trace witness on a chart gives the local norm condition
at the specified place of the function field. -/
theorem exists_functionPlace_norm_of_integral_trace_pow
    (e : E ⊗[D] B ≃ₐ[E] E ⊗[K] L)
    (f : A) {N : ℕ} (b : B) (hb : IsIntegral A b)
    (ht : Algebra.trace D B b = algebraMap A D (f ^ N))
    {n : ℕ} (hn : algebraMap A R f ∉ maximalIdeal R ^ (n + 1)) :
    ∃ w : Place k L, ∃ hw : w.restrict K = v,
      localHigherUnitGroup v (2 * (n * N) + 1) ≤
        (FunctionField.IdeleGroup.localNormOver v w hw).range :=
  exists_functionPlace_norm_of_integral_trace_pow_pi L v
    (e.trans (AlgEquiv.funUnique E Unit (E ⊗[K] L)).symm) f b hb ht hn

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
