/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.GaloisRadical
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Absolute inertia after adjoining a root of a local parameter -/

public section

namespace EtaleFundamentalGroups.Inertia

universe u v

attribute [local instance] normalizationInertiaImageAction

variable {A K L : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [IsGalois K L]

/-- On any possibly infinite Galois extension, inertia fixing the given
root has zero image under a continuous discrete character of exponent n.
Choose a single finite normal stage detecting both data. -/
theorem absolute_eq_one_of_fixed_radical (Q : Ideal (integralClosure A L)) [Q.IsMaximal]
    {π : A} (hπ : Irreducible π) {n : ℕ} (hn : IsUnit (n : A))
    {β : L} (hβ : β ^ n = algebraMap A L π)
    {D : Type v} [Group D] [TopologicalSpace D] [DiscreteTopology D]
    (χ : Gal(L/K) →ₜ* D) (hχ : ∀ g, χ g ^ n = 1)
    (σ : Gal(L/K)) (hσ : σ ∈ Q.inertia Gal(L/K)) (hfix : σ β = β) : χ σ = 1 := by
  have ho : IsOpen (χ ⁻¹' {1} ∩ (MulAction.stabilizer Gal(L/K) β : Set Gal(L/K))) :=
    ((isOpen_discrete _).preimage χ.continuous).inter (stabilizer_isOpen_of_isIntegral _)
  obtain ⟨E, _, _, he⟩ := (krullTopology_mem_nhds_one_iff_of_normal K L _).mp
    (ho.mem_nhds ⟨map_one χ, Subgroup.one_mem _⟩)
  have hb : β ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
    exact fun _ hτ => (he hτ).2
  let γ : E := ⟨β, hb⟩
  have : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable (F := K) E L
  have : IsGalois K E := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) E
  have hs : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective L
  have hk : r.ker ≤ χ.toMonoidHom.ker := by
    unfold r
    rw [E.restrictNormalHom_ker]
    exact fun _ hx => (he hx).1
  let ψ := r.liftOfSurjective hs ⟨χ.toMonoidHom, hk⟩
  have hp (g) : ψ (r g) = χ g := r.liftOfRightInverse_comp_apply _ _ _ g
  have hm (g) : ψ g ^ n = 1 := by
    obtain ⟨g, rfl⟩ := hs g
    rw [hp, hχ]
  let : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A E L := IsScalarTower.of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply A K L x).trans
      ((IsScalarTower.algebraMap_apply K E L (algebraMap A K x)))
  have hγ : γ ^ n = algebraMap A E π := by
    apply (algebraMap E L).injective
    rw [map_pow, ← IsScalarTower.algebraMap_apply]
    exact hβ
  have : Q.LiesOver (IsLocalRing.maximalIdeal A) :=
    ⟨(IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q)).symm⟩
  let P := absoluteNormalizationPrimeContraction (L := E) Q
  have hP : r σ ∈ P.inertia Gal(E/K) :=
    absoluteNormalizationPrime_inertia_map_le_contraction (K := K) (L := E) Q
      ⟨σ, hσ, rfl⟩
  rw [← hp]
  apply finite_galois_eq_one_of_fixed_radical P hπ hn hγ ψ hm (r σ) hP
  exact Subtype.ext ((AlgEquiv.restrictNormal_apply E σ γ).trans hfix)

end EtaleFundamentalGroups.Inertia
