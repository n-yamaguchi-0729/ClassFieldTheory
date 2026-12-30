/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Galois.AbsoluteAbelianization
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedNormalFiniteGalois
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization

/-! # Detection of closed absolute abelian subgroups by finite abelian extensions -/

public section

universe u

open ProCGroups.Abelian EtaleFundamentalGroups.Inertia

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K]

local notation "Ω" => SeparableClosure K
local notation "G" => Gal(Ω/K)
local notation "M" => TopologicalAbelianization.mk G
local notation "B" => TopologicalAbelianization G

/-- A Galois element maps into a prescribed closed abelian subgroup if
it acts trivially on all finite abelian extensions annihilated by that subgroup. -/
theorem mem_of_finite_tests (σ : G) (T : Subgroup B) (hT : IsClosed (T : Set B))
    (h : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E] [IsAbelianGalois K E],
      T.comap M ≤ E.fixingSubgroup → σ ∈ E.fixingSubgroup) :
    σ ∈ T.comap M := by
  let N : ClosedSubgroup G :=
    ⟨T.comap M, hT.preimage (TopologicalAbelianization.mkₜ G).continuous⟩
  have : N.toSubgroup.Normal := inferInstanceAs (T.comap M).Normal
  change σ ∈ N.toSubgroup
  rw [closedNormalSubgroup_eq_iInf_finiteGalois_fixingSubgroup K Ω N]
  simp only [Subgroup.mem_iInf]
  intro E hE
  have hle : E.toIntermediateField ≤ maximalAbelianExtension K := by
    rw [maximalAbelianExtension, IntermediateField.le_fixedField_iff_le_fixingSubgroup]
    have ht := (T.ker_le_comap M).trans hE
    rw [TopologicalAbelianization.ker_mk] at ht
    exact ht
  have : IsAbelianGalois K E.toIntermediateField :=
    IsAbelianGalois.of_algHom (IntermediateField.inclusion hle)
  exact h E.toIntermediateField hE

/-- Closed subgroups of the absolute abelian Galois group are equal as
soon as they annihilate the same finite abelian extensions. -/
theorem eq_of_finite_tests (H T : Subgroup B) (hH : IsClosed (H : Set B))
    (hT : IsClosed (T : Set B))
    (h : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E] [IsAbelianGalois K E],
      H.comap M ≤ E.fixingSubgroup ↔ T.comap M ≤ E.fixingSubgroup) : H = T :=
  Subgroup.comap_injective (TopologicalAbelianization.surjective_mk G)
    (le_antisymm (fun σ hσ => mem_of_finite_tests K σ T hT fun E _ _ hE => (h E).mpr hE hσ)
      (fun σ hσ => mem_of_finite_tests K σ H hH fun E _ _ hE => (h E).mp hE hσ))

/-- For abelian extensions, passing from a kernel to its abelian image
does not change the fixed field test. -/
theorem abelian_image_le_iff (H : Subgroup G) (E : IntermediateField K Ω)
    [FiniteDimensional K E] [IsAbelianGalois K E] :
    (H.map M).comap M ≤ E.fixingSubgroup ↔ H ≤ E.fixingSubgroup := by
  rw [Subgroup.comap_map_eq, TopologicalAbelianization.ker_mk, sup_le_iff]
  have h := finiteAbelianIntermediateField_le_maximalAbelianExtension K E
  rw [maximalAbelianExtension, IntermediateField.le_fixedField_iff_le_fixingSubgroup] at h
  exact and_iff_left h

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
