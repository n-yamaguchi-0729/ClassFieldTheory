/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.PointRule
public import Nyll.GaloisCohomology.Topology.FrobeniusGenerator

/-! # Abelian quotients at points and on test curves -/

public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale

variable {X Y T : Scheme.{u}} {Ω L E : Type u}
    [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L] [Field E] [Finite E]

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

/-- At a finite-field point every finite quotient is cyclic. -/
theorem cyclic_point_quotient (N : OpenNormalSubgroup π₁ᵉᵗ(ξ₀ E)) :
    IsCyclic (π₁ᵉᵗ(ξ₀ E) ⧸ N.toSubgroup) := by
  let := Fintype.ofFinite E
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic E (SeparableClosure E)
  let q := quotientProj N
  let f := suppliedGaloisEquivFundamentalGroup E (SeparableClosure E)
  let H := Subgroup.zpowers (q (f σ))
  have hs : Subgroup.zpowers σ ≤ (H.comap q.toMonoidHom).comap f.toMonoidHom :=
    Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers _)
  have hc : IsClosed (((H.comap q.toMonoidHom).comap f.toMonoidHom) :
      Set Gal(SeparableClosure E/E)) := ((isClosed_discrete _).preimage q.continuous).preimage
        f.continuous
  refine ⟨⟨q (f σ), fun x => ?_⟩⟩
  obtain ⟨a, rfl⟩ := quotientProj_surjective N x
  obtain ⟨b, rfl⟩ := f.surjective a
  have h : q (f b) ∈ H := Subgroup.topologicalClosure_minimal _ hs hc
    (GaloisCohomology.dense_frobenius_zpowers E (SeparableClosure E) b)
  exact Subgroup.mem_zpowers_iff.mp h

variable {G : Type*} [Group G] [TopologicalSpace G]
    {N : OpenNormalSubgroup G}

/-- A recognition criterion that is stable under taking inverse images. -/
theorem abelian_quotient_iff :
    IsMulCommutative (G ⧸ N.toSubgroup) ↔ ∀ a b : G, (a * b)⁻¹ * (b * a) ∈ N := by
  constructor
  · intro h a b
    apply (QuotientGroup.eq (s := N.toSubgroup)).mp
    change quotientProj N (a * b) = quotientProj N (b * a)
    rw [map_mul, map_mul, mul_comm']
  · intro h
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨x, rfl⟩ := quotientProj_surjective N a
    obtain ⟨y, rfl⟩ := quotientProj_surjective N b
    rw [← map_mul, ← map_mul]
    exact QuotientGroup.eq.mpr (h x y)

theorem abelian_quotient_mono {M : OpenNormalSubgroup G} (h : N ≤ M)
    (ha : IsMulCommutative (G ⧸ N.toSubgroup)) : IsMulCommutative (G ⧸ M.toSubgroup) :=
  abelian_quotient_iff.mpr fun a b => h (abelian_quotient_iff.mp ha a b)

variable [IsIntegral X] [IsIntegral Y] {z : Spec (.of Ω) ⟶ X} (i : Y ⟶ X)
    (w : Spec (.of L) ⟶ Y) (s : fiber (w ≫ i) ≅ fiber z)
    {M : OpenNormalSubgroup π₁ᵉᵗ(z)}

omit [IsSepClosed Ω] [IsSepClosed L] [IsIntegral X] in
theorem abelian_coverSubgroup (ha : IsMulCommutative (π₁ᵉᵗ(z) ⧸ M.toSubgroup)) :
    IsMulCommutative (π₁ᵉᵗ(w) ⧸ (coverSubgroup M i w s).toSubgroup) := by
  apply abelian_quotient_iff.mpr
  intro a b
  let f := pullbackQuotient (ContinuousMonoidHom.id _) i w s
  change f ((a * b)⁻¹ * (b * a)) ∈ M
  rw [map_mul, map_inv, map_mul, map_mul]
  exact abelian_quotient_iff.mp ha _ _

end AlgebraicGeometry.FiniteEtale
