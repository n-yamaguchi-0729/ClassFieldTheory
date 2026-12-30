/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.ActualWildFieldImages
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Prime-to-residue-characteristic order after killing wild inertia -/

public section

namespace EtaleFundamentalGroups.Inertia

open SchemeTheory

universe u v

attribute [local instance] normalizationCommAlgGaloisAction

variable {A K L : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [IsGalois K L]

/-- In a continuous discrete representation killing wild inertia, every
inertia element has prime-to-residue-characteristic order. The *whole*
finite quotient need not have prime-to-characteristic order. -/
theorem not_dvd_orderOf_of_kills_wild (Q : Ideal (normalizationCommAlgCat A L).carrier)
    [Q.IsMaximal]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField A) p]
    {D : Type v} [Group D] [TopologicalSpace D] [DiscreteTopology D]
    (χ : Gal(L/K) →ₜ* D)
    (hw : (actualNormalizationWildSubgroup A K L Q).map
      (actualNormalizationInertiaInclusion A K L Q).hom' ≤ χ.toMonoidHom.ker)
    (σ : Gal(L/K)) (hσ : σ ∈ Q.inertia Gal(L/K)) : ¬ p ∣ orderOf (χ σ) := by
  obtain ⟨F, _, _, hf⟩ := (krullTopology_mem_nhds_one_iff_of_normal K L _).mp
    (((isOpen_discrete ({1} : Set D)).preimage χ.continuous).mem_nhds (map_one χ))
  have : Algebra.IsSeparable K F := Algebra.isSeparable_tower_bot_of_isSeparable (F := K) F L
  have : IsGalois K F := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let E : FiniteGaloisIntermediateField K L := ⟨F⟩
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) E
  have hk : r.ker ≤ χ.toMonoidHom.ker := by
    change (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F).ker ≤ _
    rw [F.restrictNormalHom_ker]
    exact hf
  let m := Nat.card Gal(E/K)
  have hm : m ≠ 0 := Nat.card_pos.ne'
  let n := ordCompl[p] m
  have hp : r (σ ^ n) ^ (p ^ m.factorization p) = 1 := by
    rw [map_pow, ← pow_mul, mul_comm n, show p ^ m.factorization p * n = m from
      Nat.ordProj_mul_ordCompl_eq_self m p]
    exact pow_card_eq_one'
  obtain ⟨τ, hτ, he⟩ :=
    (mem_actualNormalizationWildSubgroup_field_image_iff A K L Q E p (r (σ ^ n))).mpr
      ⟨⟨σ ^ n, Subgroup.pow_mem _ hσ _, rfl⟩, _, hp⟩
  let δ : Gal(L/K) := (actualNormalizationInertiaInclusion A K L Q).hom' τ
  have ht : χ δ = 1 := hw ⟨τ, hτ, rfl⟩
  have he' : χ (δ / σ ^ n) = 1 :=
    hk (show r (δ / σ ^ n) = 1 by rw [map_div, show r δ = r (σ ^ n) from he, div_self'])
  rw [map_div, ht, map_pow, div_eq_one] at he'
  exact fun h => Nat.not_dvd_ordCompl (Fact.out : p.Prime) hm
    (h.trans (orderOf_dvd_of_pow_eq_one he'.symm))

end EtaleFundamentalGroups.Inertia
