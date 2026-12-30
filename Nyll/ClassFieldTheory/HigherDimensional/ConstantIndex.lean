/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.ProjectiveReciprocity
public import Nyll.AlgebraicCurves.Models.ZeroCycles.Constants
public import Nyll.SchemeTheory.Morphisms.ProjectiveConstants

/-! # The index and sizes of all degree fibres without geometric integrality -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    (hp : IsProjectiveMorphism p) (z : Spec (.of Ω) ⟶ X)

include hp

/-- For a smooth projective integral variety, a field of constants over
which the variety becomes geometrically integral computes the exact index.
The nonempty degree fibres all have cardinality equal to the order of
the torsion subgroup of the abelianized fundamental group. -/
theorem projective_constant_index :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K)
      (q : X ⟶ Spec (.of K)), q ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) = p ∧
      GeometricallyIntegral q ∧
      (∀ n : ℤ, n ∈ (ChowZero.degree p).range ↔ (Module.finrank k K : ℤ) ∣ n) ∧
      ∀ n : ℤ,
        let F := {a : ChowZero p // ChowZero.degree p a = (Module.finrank k K : ℤ) * n}
        Finite F ∧ Nat.card F =
          Nat.card (CommGroup.torsion (TopologicalAbelianization π₁ᵉᵗ(z))) := by
  obtain ⟨K, _, _, _, q, he, _, hq, hi⟩ := hp.exists_geometricallyIntegral_constants
  have : Finite K := Module.finite_of_finite k
  have := isProper_of_isProjectiveMorphism q hq
  have := geometricallyConnected_of_geometricallyIrreducible q
  have hs := (isClassFieldTheory q hq z).surjective_degree
  refine ⟨K, inferInstance, inferInstance, inferInstance, q, he, hi,
    ChowZero.mem_degree_range_of_constants p q he hs, fun n ↦ ?_⟩
  obtain ⟨hf, hc⟩ := projective_degree_fibres (hp := hq) q z n
  let e := ChowZero.degreeFiberChangeField p q he n
  exact ⟨Finite.of_equiv _ e, (Nat.card_congr e.symm).trans hc⟩

end HigherDimensionalClassFieldTheory
