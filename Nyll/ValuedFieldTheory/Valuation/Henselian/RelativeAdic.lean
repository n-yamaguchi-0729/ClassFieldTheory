/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Valuation.Henselian.RelativeHenselization
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Henselization at a height-one prime

For a Dedekind domain, the separable part of the adic completion is
the henselization of the fraction field at the given prime. Its integer
ring is the henselization of the corresponding discrete valuation ring.
The map on units identifies the field factors used in idèle groups. -/

@[expose] public section

namespace ValuationTheory.Henselian

open IsDedekindDomain IsLocalRing

/-- A nonzero element of an intermediate field is already a unit there. -/
theorem mem_range_units_intermediate_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    (E : IntermediateField K L) (x : Lˣ) :
    x ∈ (Units.map (algebraMap E L).toMonoidHom).range ↔ (x : L) ∈ E := by
  constructor
  · rintro ⟨u, rfl⟩
    exact (u : E).property
  · intro hx
    let y : E := ⟨x, hx⟩
    have hy : y ≠ 0 := fun h => x.ne_zero (congrArg Subtype.val h)
    exact ⟨Units.mk0 y hy, Units.ext rfl⟩

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R)

/-- The valuation of the completion restricts to the discrete valuation
associated with the prime. -/
theorem comap_adicCompletionIntegers :
    (v.adicCompletionIntegers K).comap (algebraMap K (v.adicCompletion K)) =
      (v.valuation K).valuationSubring := by
  ext x
  change Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1 ↔ v.valuation K x ≤ 1
  exact iff_of_eq (congrArg (· ≤ 1) (HeightOneSpectrum.adicCompletion.valued_coe K v x))

variable (A : ValuationSubring K)
    (hA : (v.adicCompletionIntegers K).comap (algebraMap K (v.adicCompletion K)) = A)
    (E : IntermediateField K (v.adicCompletion K))

/-- The original local ring maps into the valuation ring of an
intermediate field inside the completion. -/
noncomputable def adicIntegerMap :
    A →+* (v.adicCompletionIntegers K).comap (algebraMap E (v.adicCompletion K)) :=
  (algebraMap K E).restrict A _ (fun x hx => by
    change x ∈ (v.adicCompletionIntegers K).comap (algebraMap K (v.adicCompletion K))
    rwa [hA])

/-- The local extension from the DVR to the integers of the separable
part of the completion is the henselization. -/
theorem isHenselization_adicIntegerMap
    (hE : E = separableClosure K (v.adicCompletion K)) :
    letI := (adicIntegerMap K v A hA E).toAlgebra
    IsHenselization A (ResidueField A) ↥((v.adicCompletionIntegers K).comap
      (algebraMap E (v.adicCompletion K))) := by
  subst E
  subst A
  exact isHenselization_separableIntegerMap_of_complete (v.denseRange_algebraMap K)

include hA in
/-- Universal property of the henselization of the discretely valued
fraction field at a height-one prime. -/
theorem existsUnique_valuationEmbedding_adic
    (hE : E = separableClosure K (v.adicCompletion K))
    {M : Type*} [Field M] [Algebra K M] (W : ValuationSubring M) [HenselianLocalRing W]
    (hW : W.comap (algebraMap K M) = A) :
    ∃! φ : E →ₐ[K] M, W.comap φ.toRingHom =
      (v.adicCompletionIntegers K).comap (algebraMap E (v.adicCompletion K)) := by
  subst E
  exact existsUnique_valuationEmbedding_separableClosure
    (v.denseRange_algebraMap K) W (hW.trans hA.symm)

end ValuationTheory.Henselian
