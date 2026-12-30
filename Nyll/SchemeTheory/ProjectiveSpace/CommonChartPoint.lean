/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.AwayRatio
public import Nyll.SchemeTheory.ProjectiveSpace.ProjectiveSpaceIntegral

/-! # A rational point common to all standard charts -/

public section

universe u

open CategoryTheory TopologicalSpace HomogeneousLocalization
open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one iSup_basicOpen_X_eq_top)

namespace AlgebraicGeometry.ProjSpace

attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj

variable (K : Type u) [Field K] (n : ℕ)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K
local notation "chart" => fun i : Fin (n + 1) ↦
  Proj.awayι 𝒜 (MvPolynomial.X i) (X_mem_one K n i) one_pos

/-- Every point with values in a field factors through one of the standard charts. -/
theorem exists_lift_to_chart {L : Type u} [Field L] (x : Spec (.of L) ⟶ Proj 𝒜) :
    ∃ i, Set.range x ⊆ Set.range (chart i) := by
  let a : Spec (.of L) := IsLocalRing.closedPoint L
  have h : x a ∈ ⨆ i : Fin (n + 1), Proj.basicOpen 𝒜 (MvPolynomial.X i) := by
    rw [iSup_basicOpen_X_eq_top]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
  refine ⟨i, ?_⟩
  rintro _ ⟨b, rfl⟩
  change x b ∈ (chart i).opensRange
  rw [Proj.opensRange_awayι, Subsingleton.elim b a]
  exact hi

/-- A section with homogeneous coordinates all one is in every chart.
This works over finite fields and in dimension zero. -/
theorem exists_section_all_charts :
    ∃ s : Spec (.of K) ⟶ Proj 𝒜, s ≫ π K n = 𝟙 _ ∧
      ∀ i, Set.range s ⊆ Set.range (chart i) := by
  obtain ⟨a, ha⟩ := exists_algHom_away_apply_ratio_eq K n 0 (fun _ ↦ (1 : K)) rfl
  let z := Spec.map (CommRingCat.ofHom a.toRingHom)
  refine ⟨z ≫ chart 0, ?_, ?_⟩
  · have e : a.toRingHom.comp (algebraMap K _) = RingHom.id K := RingHom.ext a.commutes
    unfold z
    rw [Category.assoc, awayι_comp_π, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e,
      CommRingCat.ofHom_id, Spec.map_id]
  · intro i
    rintro _ ⟨p, rfl⟩
    change (chart 0) (z p) ∈ (chart i).opensRange
    rw [Proj.opensRange_awayι, ← Scheme.Hom.mem_preimage,
      Proj.awayι_preimage_basicOpen 𝒜 _ _ (X_mem_one K n i) one_pos]
    have hr : Away.isLocalizationElem (X_mem_one K n 0) (X_mem_one K n i) = ratio K n 0 i := by
      simp only [Away.isLocalizationElem, pow_one, ratio]
    rw [hr]
    change a (ratio K n 0 i) ∉ (p : PrimeSpectrum K).asIdeal
    rw [ha i]
    exact (p : PrimeSpectrum K).isPrime.one_notMem

end AlgebraicGeometry.ProjSpace
