/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RealizationOpen

/-! # Effectivity of covering data trivialized by a finite étale cover

The degree of the simultaneous lifts is chosen prime to the order of
the finite quotient. Marking representatives of that quotient fixes the
same normal subgroup on every subsequent curve.
-/

public section

universe u

open CategoryTheory TopologicalSpace HigherDimensionalClassFieldTheory.Wiesend
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale.CoveringDatum

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)} [Smooth p]
    [QuasiCompact p] [IsSeparated p] {D : CoveringDatum p} {z : Spec (.of Ω) ⟶ X}
    {N : OpenNormalSubgroup π₁ᵉᵗ(z)} (h : D.TrivializedBy N)
    (hd : 0 < topologicalKrullDim X)

local notation "G" => π₁ᵉᵗ(z) ⧸ (N : Subgroup π₁ᵉᵗ(z))
local notation "δ" => quotientProj N

include h hd in
/-- The image of the curve subgroup satisfies every marked splitting
condition, including those specified over the original residue fields. -/
private theorem TrivializedBy.at_marked_points {S : Set X}
    (hr : HasFrobeniusRepresentatives δ S) (C : ClosedCurve p) {n : ℕ}
    (hc : n.Coprime (Nat.card G)) (hl : C.inclusion.LiftsFiniteFieldPoints S n) :
    ∃ M : OpenNormalSubgroup π₁ᵉᵗ(z), N ≤ M ∧
      ∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X) {g : π₁ᵉᵗ(z)},
        Set.range x ⊆ S → IsFieldFrobenius z x g → (g ∈ M ↔ splitsAt (D.point x)) := by
  have : SmoothOfRelativeDimension 1 (C.inclusion ≫ p) := by
    rw [C.inclusion_base]
    infer_instance
  let w := C.normalized.genericExtensionMorphism (AlgebraicClosure C.normalized.functionField)
  let s := (nonempty_fiber_iso (w ≫ C.inclusion) z).some
  obtain ⟨M, hm, he⟩ := h.descend C.inclusion w s (hr.surjective hc hl w s)
  refine ⟨M, hm, ?_⟩
  intro E _ _ x g hx hg
  obtain ⟨F, _, _, _, y, hy, hn⟩ := hl x hx
  obtain ⟨a, ha⟩ := exists_fieldFrobenius z (y ≫ C.inclusion)
  have ht := splits_on_curve C.inclusion w s he y ha
  rw [hy] at ha ht
  subst n
  refine (hg.mem_iff_extension hm ha hc).trans (ht.trans ?_)
  exact (D.splitsAt_extension hd x F).trans
    (pow_mem_iff_of_coprime (D.point x).toSubgroup (D.point_pow_mem N hd h x) hc)

include hd h in
/-- Kerz–Schmidt 3.7 in the finite étale trivialization case. No
commutativity, projectivity, or ramification condition is imposed. -/
theorem TrivializedBy.exists_realization :
    ∃ M : OpenNormalSubgroup π₁ᵉᵗ(z), N ≤ M ∧ D.Realizes M := by
  obtain ⟨Y, j, _, _, hl⟩ := exists_marked_normalized_open p hd
  obtain ⟨A, hA, hr⟩ := representatives_in_open p δ (quotientProj_surjective N) j
  obtain ⟨n, C, _, hc, ht⟩ := hl hA (Nat.card G) Nat.card_pos
  obtain ⟨M, hm, he⟩ := h.at_marked_points hd hr C hc ht
  let U : X.Opens := ⟨Set.range j, j.isOpenMap.isOpen_range⟩
  refine ⟨M, hm, D.realizes_of_open_splitting M hd U (Set.range_nonempty j) ?_⟩
  intro E _ _ x g hx hg
  have hf := (Set.finite_range x).preimage j.isOpenEmbedding.injective.injOn
  let S := A ∪ j ⁻¹' Set.range x
  have hu : j '' A ⊆ j '' S := Set.image_mono Set.subset_union_left
  have hr' : HasFrobeniusRepresentatives δ (j '' S) := by
    intro b
    obtain ⟨L, _, _, y, a, hy, ha, hb⟩ := hr b
    exact ⟨L, inferInstance, inferInstance, y, a, hy.trans hu, ha, hb⟩
  obtain ⟨m, C', _, hc', ht'⟩ := hl (hA.union hf) (Nat.card G) Nat.card_pos
  obtain ⟨M', hm', he'⟩ := h.at_marked_points hd hr' C' hc' ht'
  obtain ⟨F, _, _, y, a, hy, ha, hag⟩ := hr (δ g)
  have hx' : Set.range x ⊆ j '' S :=
    (Set.image_preimage_eq_of_subset hx).ge.trans (Set.image_mono Set.subset_union_right)
  exact (mem_iff_of_quotient_eq hm hag.symm).trans ((he y hy ha).trans
    ((he' y (hy.trans hu) ha).symm.trans
      ((mem_iff_of_quotient_eq hm' hag).trans (he' x hx' hg))))

include hd in
/-- Effectivity is equivalent to the existence of a finite étale
trivialization, and the realizing normal subgroup is unique. -/
theorem existsUnique_iff_trivialized :
    (∃! M : OpenNormalSubgroup π₁ᵉᵗ(z), D.Realizes M) ↔
      ∃ N : OpenNormalSubgroup π₁ᵉᵗ(z), D.TrivializedBy N := by
  constructor
  · rintro ⟨M, hm, _⟩
    refine ⟨M, ?_⟩
    intro Y _ i _ _ K _ _ w s
    exact (hm.2 i w s).le
  · rintro ⟨N, ht⟩
    obtain ⟨M, _, hm⟩ := ht.exists_realization hd
    exact ⟨M, hm, fun _ he ↦ D.unique_of_dense M (dense_fieldFrobeniusElements_smooth p z) he hm⟩

end AlgebraicGeometry.FiniteEtale.CoveringDatum
