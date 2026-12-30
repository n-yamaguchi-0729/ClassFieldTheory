/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.Splitting

/-! # Descending a trivialized datum from a curve with full monodromy -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale

variable {k E F Ω L : Type u} [Field k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] [Field E] [Finite E] [Field F] [Finite F] [Algebra E F]
    {X C : Scheme.{u}} [IsIntegral X] [IsIntegral C] {p : X ⟶ Spec (.of k)}
    {z : Spec (.of Ω) ⟶ X} {x : Spec (.of E) ⟶ X}
    {N M : OpenNormalSubgroup π₁ᵉᵗ(z)} {D : CoveringDatum p}

local notation "G" => π₁ᵉᵗ(z) ⧸ (N : Subgroup π₁ᵉᵗ(z))

theorem mem_iff_of_quotient_eq {A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] {N M : OpenNormalSubgroup A} (h : N ≤ M) {a b : A}
    (he : quotientProj N a = quotientProj N b) : a ∈ M ↔ b ∈ M := by
  have ht : a⁻¹ * b ∈ M := h (QuotientGroup.eq.mp he)
  exact ⟨fun ha ↦ (M.toSubgroup.mul_mem_cancel_left (M.toSubgroup.inv_mem ha)).mp ht,
    fun hb ↦ M.toSubgroup.inv_mem_iff.mp ((M.toSubgroup.mul_mem_cancel_right hb).mp ht)⟩

/-- A coprime extension does not change the splitting test in any
intermediate quotient. -/
theorem IsFieldFrobenius.mem_iff_extension (h : N ≤ M) {g : π₁ᵉᵗ(z)}
    (hg : IsFieldFrobenius z x g) {a : π₁ᵉᵗ(z)}
    (ha : IsFieldFrobenius z (Spec.algebraMap E F ≫ x) a)
    (hc : (Module.finrank E F).Coprime (Nat.card G)) : g ∈ M ↔ a ∈ M :=
  (pow_mem_iff_of_coprime M.toSubgroup (h (pow_card_mem_openNormal N g)) hc).symm.trans
    ((hg.extension F).mem_iff ha M)

namespace CoveringDatum

variable (i : C ⟶ X) [IsFinite i] [SmoothOfRelativeDimension 1 (i ≫ p)]
    (w : Spec (.of L) ⟶ C) (s : fiber (w ≫ i) ≅ fiber z)

omit [IsSepClosed Ω] [IsIntegral X] in
/-- The image of the curve subgroup in the finite quotient gives a
global candidate. This step uses no commutativity or control at infinity. -/
theorem TrivializedBy.descend (h : D.TrivializedBy N)
    (hs : Function.Surjective (pullbackQuotient (quotientProj N) i w s)) :
    ∃ M : OpenNormalSubgroup π₁ᵉᵗ(z), N ≤ M ∧ coverSubgroup M i w s = D.curve i w := by
  let f := (pullbackQuotient (quotientProj N) i w s).toMonoidHom
  let H := (D.curve i w).toSubgroup
  have hk : f.ker ≤ H := by
    intro g hg
    apply h i w s
    exact (QuotientGroup.eq_one_iff (s.conjAut (fundamentalGroupHom i w g))).mp hg
  let K : OpenNormalSubgroup G :=
    { toOpenSubgroup := ⟨H.map f, isOpen_discrete _⟩
      isNormal' := Subgroup.Normal.map (D.curve i w).isNormal' f hs }
  let M := ProCGroups.OpenNormalSubgroup.comap (quotientProj N).toMonoidHom
    (quotientProj N).continuous K
  refine ⟨M, ?_, ?_⟩
  · intro a ha
    change quotientProj N a ∈ K
    rw [show quotientProj N a = 1 from (QuotientGroup.eq_one_iff _).mpr ha]
    exact K.toSubgroup.one_mem
  · ext a
    change a ∈ (H.map f).comap f ↔ a ∈ H
    rw [Subgroup.comap_map_eq_self hk]

/-- On the image of a test curve realizing a candidate, splitting
is read off from that candidate on the full fundamental group. -/
theorem splits_on_curve (he : coverSubgroup M i w s = D.curve i w)
    (y : Spec (.of E) ⟶ C) {g : π₁ᵉᵗ(z)} (hg : IsFieldFrobenius z (y ≫ i) g) :
    g ∈ M ↔ splitsAt (D.point (y ≫ i)) :=
  hg.mem_iff_splitsAt M (D.point_of_curve i w s he y)

end CoveringDatum

end AlgebraicGeometry.FiniteEtale
