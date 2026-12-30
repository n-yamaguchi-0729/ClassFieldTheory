/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianCompletion
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianIdeles
public import Nyll.ValuedFieldTheory.Valuation.Henselian.RelativeAdic
public import Mathlib.FieldTheory.AlgebraicClosure

/-! # The henselization at a function-field place

The field defining a henselian idèle component is initial among
Henselian valued extensions at the place. Its integers are the ordinary
henselization of the given local ring. For global function fields the
entire relative algebraic closure in the completion gives the same field. -/

@[expose] public section

namespace FunctionField.RayClass

open AlgebraicCurve IsLocalRing ValuationTheory.Henselian

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (w : Place k K)

/-- Restricting the completed valuation ring recovers the original place. -/
theorem comap_completionIntegers_eq_place :
    w.adicCompletionIntegers.comap (algebraMap K w.adicCompletion) =
      w.toValuationSubring :=
  (comap_adicCompletionIntegers K w.heightOneSpectrum).trans w.adicValuation_valuationSubring

/-- Canonical local map to the integers in the relative separable closure. -/
noncomputable def henselianPlaceIntegerMap :
    w.toValuationSubring →+* w.adicCompletionIntegers.comap
      (algebraMap (separableClosure K w.adicCompletion) w.adicCompletion) :=
  adicIntegerMap K w.heightOneSpectrum _ (comap_completionIntegers_eq_place w) _

/-- The integer ring in the henselian component is the henselization of
the local ring at the place. -/
theorem isHenselization_henselianPlaceIntegerMap :
    letI := (henselianPlaceIntegerMap w).toAlgebra
    IsHenselization w.toValuationSubring (ResidueField w.toValuationSubring)
      ↥(w.adicCompletionIntegers.comap
        (algebraMap (separableClosure K w.adicCompletion) w.adicCompletion)) :=
  isHenselization_adicIntegerMap K w.heightOneSpectrum _
    (comap_completionIntegers_eq_place w) _ rfl

/-- The field in the henselian component has the universal property at
the original function-field place. -/
theorem existsUnique_henselianPlaceEmbedding {M : Type*} [Field M] [Algebra K M]
    (W : ValuationSubring M) [HenselianLocalRing W]
    (hW : W.comap (algebraMap K M) = w.toValuationSubring) :
    ∃! φ : separableClosure K w.adicCompletion →ₐ[K] M,
      W.comap φ.toRingHom = w.adicCompletionIntegers.comap
        (algebraMap (separableClosure K w.adicCompletion) w.adicCompletion) :=
  existsUnique_valuationEmbedding_adic K w.heightOneSpectrum _
    (comap_completionIntegers_eq_place w) _ rfl W hW

/-- A henselian idèle is precisely an idèle whose omitted components
come from the multiplicative groups of the henselizations. -/
theorem mem_henselianIdeles_iff_mem_henselianPlace_range
    {I : Type*} (v : I → Place k K) (a : IdeleGroup k K) :
    a ∈ henselianIdeles v ↔ ∀ w, w ∉ Set.range v →
      a w ∈ (Units.map (algebraMap
        (separableClosure K w.adicCompletion) w.adicCompletion).toMonoidHom).range := by
  simp only [mem_range_units_intermediate_iff]
  rfl

variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K]

/-- Even in positive characteristic no further algebraic elements occur
in the completed global function field beyond the henselization. -/
theorem algebraicClosure_eq_henselianPlace :
    algebraicClosure K w.adicCompletion = separableClosure K w.adicCompletion := by
  ext x
  rw [mem_algebraicClosure_iff, mem_separableClosure_iff]
  exact ⟨isSeparable_of_completion_isAlgebraic w, fun h => h.isIntegral.isAlgebraic⟩

end FunctionField.RayClass
