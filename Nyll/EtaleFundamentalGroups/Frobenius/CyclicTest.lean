/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.SplitClosedFibre
public import Nyll.EtaleFundamentalGroups.Frobenius.QuotientTest
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # Detecting field Frobenius by cyclic quotients on finite covers -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [IsIntegral X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {z : Spec (.of Ω) ⟶ X} {G : Type v} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] (δ : π₁ᵉᵗ(z) →ₜ* G)
    (hs : Function.Surjective δ)

omit [Finite G] in
include hs in
/-- Realize subgroup membership by complete splitting, with degree equal
to the subgroup index. -/
theorem exists_splitting_cover (H : Subgroup G) [H.Normal] :
    ∃ (W : FiniteEtale X) (_ : IsGalois W), Nat.card ((fiber z).obj W) = H.index ∧
      ∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X)
        (g : π₁ᵉᵗ(z)), IsFieldFrobenius z x g →
        (δ g ∈ H ↔ ∃ b : Spec (.of E) ⟶ W.left, b ≫ W.hom = x) := by
  let U : OpenNormalSubgroup π₁ᵉᵗ(z) :=
    ⟨⟨H.comap δ.toMonoidHom, (isOpen_discrete _).preimage δ.continuous⟩, inferInstance⟩
  obtain ⟨W, hW, w, hw⟩ := exists_galois_object_point_stabilizer_eq_any_universe (fiber z) U
  refine ⟨W, hW, ?_, ?_⟩
  · rw [← MulAction.index_stabilizer_of_transitive (G := π₁ᵉᵗ(z)) w, hw]
    exact H.index_comap_of_surjective (f := δ.toMonoidHom) hs
  intro E _ _ x g hg
  rw [← hg.mem_stabilizer_iff_lift W w]
  change g ∈ U.toSubgroup ↔ g ∈ MulAction.stabilizer π₁ᵉᵗ(z) w
  rw [hw]

omit [DiscreteTopology G] in
/-- Taking positive powers in a finite quotient amounts to extending
the residue field of a representative. -/
theorem exists_fieldFrobenius_of_mem_zpowers {E : Type u} [Field E] [Finite E]
    {x : Spec (.of E) ⟶ X} {g : π₁ᵉᵗ(z)} (hg : IsFieldFrobenius z x g)
    (a : G) (ha : a ∈ Subgroup.zpowers (δ g)) :
    ∃ b ∈ fieldFrobeniusElements z, δ b = a := by
  obtain ⟨n, hn⟩ : a ∈ Submonoid.powers (δ g) := mem_powers_iff_mem_zpowers.mpr ha
  let d := n + orderOf (δ g)
  have hd : 0 < d := Nat.add_pos_right _ (orderOf_pos _)
  have : NeZero d := ⟨hd.ne'⟩
  let _ := Fintype.ofFinite E
  have : Fact (ringChar E).Prime := ⟨CharP.char_is_prime E _⟩
  let L := ULift.{u} (FiniteField.Extension E (ringChar E) d)
  have hL : Module.finrank E L = d := by
    unfold L
    rw [finrank_ulift, FiniteField.finrank_extension]
  exact ⟨_, (hg.extension L).mem, by
    rw [map_pow, hL, show d = n + orderOf (δ g) from rfl, pow_add, pow_orderOf_eq_one, mul_one]
    exact hn⟩

omit [Finite G] in
include hs in
/-- Passing to the connected cover of the inverse image of a cyclic
subgroup reduces a prescribed Frobenius value to an abelian test. -/
theorem exists_cyclic_test [IsNormalIntegral X] (a : G) :
    ∃ (W : FiniteEtale X) (_ : IsIntegral W.left)
      (w : Spec (.of Ω) ⟶ W.left) (χ : π₁ᵉᵗ(w) →ₜ* Subgroup.zpowers a),
      Function.Surjective χ ∧
      (∀ b ∈ fieldFrobeniusElements w, ∃ g ∈ fieldFrobeniusElements z, δ g = (χ b).val) := by
  let H := Subgroup.zpowers a
  let U : OpenSubgroup π₁ᵉᵗ(z) :=
    ⟨H.comap δ.toMonoidHom, (isOpen_discrete _).preimage δ.continuous⟩
  obtain ⟨W, hW, w, he, e, ht⟩ :=
    exists_connectedCover_lift_fundamentalGroup_equiv_openSubgroup z U
  let v : U →* H := (δ.toMonoidHom.comp U.toSubgroup.subtype).codRestrict H (fun b ↦ b.property)
  have hv : Continuous v := (δ.continuous.comp continuous_subtypeVal).subtype_mk _
  let χ : π₁ᵉᵗ(w) →ₜ* H := ⟨v.comp e.toMonoidHom, hv.comp e.continuous⟩
  have := isConnected_of_connectedSpace_left W
  have hI := EtaleFundamentalGroups.isIntegral_left_of_isConnected_finiteEtale W
  refine ⟨W, hI, w, χ, ?_, ?_⟩
  · intro b
    obtain ⟨g, hg⟩ := hs b.val
    obtain ⟨c, hc⟩ := e.surjective ⟨g, show δ g ∈ H by rw [hg]; exact b.property⟩
    refine ⟨c, ?_⟩
    change v (e c) = b
    rw [hc]
    exact Subtype.ext hg
  · rintro b ⟨E, _, _, x, hb⟩
    subst z
    refine ⟨_, (hb.map (Y := X) W.hom).mem (X := X), ?_⟩
    exact congrArg δ (ht b).symm

end AlgebraicGeometry.FiniteEtale
