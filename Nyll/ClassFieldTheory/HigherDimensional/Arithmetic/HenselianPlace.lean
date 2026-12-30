/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianClasses
public import Nyll.ValuedFieldTheory.Valuation.Henselian.RelativeAdic
public import Mathlib.FieldTheory.AlgebraicClosure

/-! # The henselization at a finite place of a number field

At a finite place, the algebraic part of the completion used by the
arithmetic idèles is the henselization. This identifies its integer ring
with the usual henselization of the discrete valuation ring, and gives
the universal property over all Henselian valued extensions. -/

@[expose] public section

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

open scoped NumberField
open IsDedekindDomain IsLocalRing ValuationTheory.Henselian

variable (K : Type*) [Field K]

/-- The local subgroup used in the arithmetic idèles is exactly the image
of the multiplicative group of the relative algebraic closure. -/
theorem henselianUnits_eq_units_range (L : Type*) [Field L] [Algebra K L] :
    henselianUnits K L =
      (Units.map (algebraMap (algebraicClosure K L) L).toMonoidHom).range := by
  ext x
  rw [mem_range_units_intermediate_iff, mem_algebraicClosure_iff]
  rfl

variable [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- At a finite place every algebraic element of the completion is separable. -/
theorem algebraicClosure_eq_henselianPlace :
    algebraicClosure K (v.adicCompletion K) = separableClosure K (v.adicCompletion K) := by
  ext x
  rw [mem_algebraicClosure_iff', mem_separableClosure_iff]
  exact ⟨fun h => PerfectField.separable_of_irreducible (minpoly.irreducible h),
    fun h => h.isIntegral⟩

/-- Canonical map to the integers in the algebraic part of the completion. -/
noncomputable def henselianPlaceIntegerMap :
    (v.valuation K).valuationSubring →+* (v.adicCompletionIntegers K).comap
      (algebraMap (algebraicClosure K (v.adicCompletion K)) (v.adicCompletion K)) :=
  adicIntegerMap K v _ (comap_adicCompletionIntegers K v) _

/-- The integers in the algebraic part of the completion form the
henselization at the finite place. -/
theorem isHenselization_henselianPlaceIntegerMap :
    letI := (henselianPlaceIntegerMap K v).toAlgebra
    IsHenselization (v.valuation K).valuationSubring
      (ResidueField (v.valuation K).valuationSubring)
      ↥((v.adicCompletionIntegers K).comap
        (algebraMap (algebraicClosure K (v.adicCompletion K)) (v.adicCompletion K))) :=
  isHenselization_adicIntegerMap K v _ (comap_adicCompletionIntegers K v) _
    (algebraicClosure_eq_henselianPlace K v)

/-- The field defining the henselian multiplicative group at a finite
place has the universal property of the henselization of the number field. -/
theorem existsUnique_henselianPlaceEmbedding {M : Type*} [Field M] [Algebra K M]
    (W : ValuationSubring M) [HenselianLocalRing W]
    (hW : W.comap (algebraMap K M) = (v.valuation K).valuationSubring) :
    ∃! φ : algebraicClosure K (v.adicCompletion K) →ₐ[K] M,
      W.comap φ.toRingHom = (v.adicCompletionIntegers K).comap
        (algebraMap (algebraicClosure K (v.adicCompletion K)) (v.adicCompletion K)) :=
  existsUnique_valuationEmbedding_adic K v _ (comap_adicCompletionIntegers K v) _
    (algebraicClosure_eq_henselianPlace K v) W hW

/-- At each omitted finite place an arithmetic henselian idèle comes
from the multiplicative group of the henselization. -/
theorem mem_henselianIdeles_iff_mem_henselianPlace_range
    (U : Set (HeightOneSpectrum (𝓞 K))) (a : IdeleGroup K) :
    a ∈ henselianIdeles K U ↔
      (∀ w : NumberField.InfinitePlace K,
        IsAlgebraic K (IdeleGroup.infiniteComponent w a : w.Completion)) ∧
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ U →
        IdeleGroup.finiteComponent v a ∈ (Units.map (algebraMap
          (algebraicClosure K (v.adicCompletion K)) (v.adicCompletion K)).toMonoidHom).range := by
  simp only [mem_henselianIdeles, mem_range_units_intermediate_iff, mem_algebraicClosure_iff]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
