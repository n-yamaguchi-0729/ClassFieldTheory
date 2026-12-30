/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.PrimaryBound
public import Nyll.EtaleFundamentalGroups.CoveringData.Realizability

/-! # Open image criterion for simultaneous realization of all primary parts -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale

namespace SplittingRule

variable {X Y T : Scheme.{u}} {Ω L E : Type u}
    [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L] [Field E] [Finite E]

variable {D : SplittingRule X}

variable [IsIntegral X] [IsIntegral Y] {z : Spec (.of Ω) ⟶ X} {y : Spec (.of L) ⟶ Y}

/-- Intersecting infinitely many open normal subgroups preserves openness
when a fixed open subgroup is contained in every member. -/
theorem HasPoints.of_primary_subgroup (h : D.HasPoints) (H : OpenSubgroup π₁ᵉᵗ(z))
    (he : ∀ ℓ : ℕ, ℓ.Prime → ∃ N : OpenNormalSubgroup π₁ᵉᵗ(z),
      (D.primary ℓ).Fits N ∧ H.toSubgroup ≤ N.toSubgroup) : D.Realizable := by
  choose N hn hle using fun ℓ : Nat.Primes => he ℓ ℓ.property
  let K := ⨅ ℓ : Nat.Primes, (N ℓ).toSubgroup
  have ho : IsOpen (K : Set π₁ᵉᵗ(z)) := Subgroup.isOpen_mono (le_iInf hle) H.isOpen
  let M : OpenNormalSubgroup π₁ᵉᵗ(z) :=
    { toOpenSubgroup := ⟨K, ho⟩
      isNormal' := Subgroup.normal_iInf_normal fun ℓ => (N ℓ).isNormal' }
  refine Effective.realizable (z := z) ⟨M, ?_⟩
  intro E _ _ x g hg
  change g ∈ K ↔ D.splits x
  rw [h.splits_iff_all_primary, Subgroup.mem_iInf]
  exact ⟨fun h ℓ hl => (hn ⟨ℓ, hl⟩ x hg).mp (h ⟨ℓ, hl⟩),
    fun h ℓ => (hn ℓ x hg).mpr (h _ ℓ.property)⟩

omit [IsSepClosed L] [IsIntegral Y] in
/-- Use the image of a test curve or a closed point in a compact quotient.
An auxiliary open subgroup handles exceptional primes separately. -/
theorem HasPoints.of_primary_image (h : D.HasPoints) {B : Type*} [Group B]
    [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B] [T2Space B]
    (φ : π₁ᵉᵗ(z) →ₜ* B) (ψ : π₁ᵉᵗ(y) →ₜ* B) (ho : IsOpen (Set.range ψ))
    (K : OpenNormalSubgroup π₁ᵉᵗ(y)) (U : OpenNormalSubgroup π₁ᵉᵗ(z))
    (he : ∀ ℓ : ℕ, ℓ.Prime → ∃ N : OpenNormalSubgroup π₁ᵉᵗ(z),
      (D.primary ℓ).Fits N ∧ (U ≤ N ∨
        ∀ a b, b ∈ K → φ a = ψ b → a ∈ N)) : D.Realizable := by
  let H := K.toSubgroup.map ψ.toMonoidHom
  have hop : IsOpen (H : Set B) := by
    have hi : H.FiniteIndex := by
      constructor
      unfold H
      rw [Subgroup.index_map]
      have := Subgroup.quotient_finite_of_isOpen ψ.toMonoidHom.range ho
      have := Subgroup.quotient_finite_of_isOpen (K.toSubgroup ⊔ ψ.toMonoidHom.ker)
        (Subgroup.isOpen_mono le_sup_left K.toOpenSubgroup.isOpen)
      exact mul_ne_zero Subgroup.index_ne_zero_of_finite Subgroup.index_ne_zero_of_finite
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (K.toOpenSubgroup.isClosed.isCompact.image ψ.continuous).isClosed
  apply h.of_primary_subgroup (z := z)
    ⟨U.toSubgroup ⊓ H.comap φ.toMonoidHom,
      U.toOpenSubgroup.isOpen.inter (hop.preimage φ.continuous)⟩
  intro ℓ hℓ
  obtain ⟨N, hn, hs⟩ := he ℓ hℓ
  refine ⟨N, hn, ?_⟩
  rintro a ⟨ha, b, hb, he⟩
  exact hs.elim (fun hu => hu ha) (fun hh => hh a b hb he.symm)

end SplittingRule

end AlgebraicGeometry.FiniteEtale
