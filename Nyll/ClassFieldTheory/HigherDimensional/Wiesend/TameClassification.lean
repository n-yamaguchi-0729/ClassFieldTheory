/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameSequence
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameNorm
import Nyll.GaloisCohomology.ProfiniteIntegers.GeometricOpenSubgroup

/-! # Classification of tame norm groups -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend.TameSequence

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)} [Smooth p] [IsSeparated p]
    [QuasiCompact p] {z : Spec (.of Ω) ⟶ X} (h : TameSequence p z)
    (N : AddSubgroup (TameClasses p))

include h

/-- Since the tame class group is discrete, the degree test applies
to every subgroup. -/
theorem finite_quotient_iff :
    Finite (TameClasses p ⧸ N) ↔ N.map (tameDegree p) ≠ ⊥ := by
  have hd : (tameDegree p).range ≠ ⊥ := by
    obtain ⟨t, ht⟩ := exists_positive_cycle p
    intro he
    have hm : tameDegree p (tameQuotient p (cycles p t)) ∈ (tameDegree p).range := ⟨_, rfl⟩
    rw [he, AddSubgroup.mem_bot, tameDegree_mk, degree_cycles] at hm
    exact ht.ne' hm
  rw [finite_quotient_iff_degree _ N hd, and_iff_right]
  have := h.finite
  change (N.addSubgroupOf (tameDegree p).ker).index ≠ 0
  rw [← AddSubgroup.finiteIndex_iff, AddSubgroup.finiteIndex_iff_finite_quotient]
  infer_instance

/-- A finite quotient of tame classes admits a unique continuous
extension to the tame abelian fundamental group. -/
theorem extension [Finite (TameClasses p ⧸ N)] :
    ∃! ψ : Additive (TameAbelian p z) →+ (TameClasses p ⧸ N),
      Continuous ψ ∧ ψ.comp (tameReciprocity p z) = QuotientAddGroup.mk' N := by
  have := h.finite
  have : Finite (TameClasses p ⧸ (QuotientAddGroup.mk' N).ker) := by
    rw [QuotientAddGroup.ker_mk']
    infer_instance
  exact existsUnique_geometric_extension (tameDegree p) (tameReciprocity p z)
    (tameProfiniteDegree p z) (tameDegree_reciprocity p z) continuous_of_discreteTopology
    h.injective (dense_tameReciprocity p z) (Set.toFinite _).isCompact
    (QuotientAddGroup.mk' N) continuous_of_discreteTopology

theorem exists_abelian_cover [Finite (TameClasses p ⧸ N)] :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      TameCover p V ∧ tameNorm p V = N := by
  obtain ⟨ψ, ⟨hc, he⟩, _⟩ := h.extension N
  let g := ψ.comp (toTame p z).toMonoidHom.toAdditive
  have hg : Continuous g := hc.comp (toTame p z).continuous
  let U : OpenAddSubgroup (Additive (TopologicalAbelianization π₁ᵉᵗ(z))) :=
    ⟨g.ker, (isOpen_discrete {0}).preimage hg⟩
  have hN : Corresponds (reciprocity p z) (N.comap (tameQuotient p)) := by
    apply corresponds_of_dense _ _ (dense_reciprocity p z)
    refine ⟨U, ?_⟩
    ext a
    change ψ.comp (tameReciprocity p z) (tameQuotient p a) = 0 ↔ tameQuotient p a ∈ N
    rw [he]
    exact QuotientAddGroup.eq_zero_iff _
  obtain ⟨V, hv, ha, hn, _⟩ := exists_abelian_cover_of_corresponds z _ hN
  refine ⟨V, hv, ha, ?_, ?_⟩
  · rw [tameCover_iff_wild_le, hn]
    intro a ha
    change tameQuotient p a ∈ N
    have he : tameQuotient p a = 0 := (QuotientAddGroup.eq_zero_iff a).mpr ha
    rw [he]
    exact N.zero_mem
  · rw [tameNorm_eq, hn, AddSubgroup.map_comap_eq_self_of_surjective (surjective_tameQuotient p)]

theorem norm_iff :
    (∃ V : FiniteEtale X, ConnectedSpace V.left ∧ TameCover p V ∧ tameNorm p V = N) ↔
      Finite (TameClasses p ⧸ N) := by
  constructor
  · rintro ⟨V, _, ht, rfl⟩
    exact (ht.index (Classical.arbitrary X)).1
  · intro hf
    obtain ⟨V, _, _, ht, he⟩ := h.exists_abelian_cover N
    exact ⟨V, connectedSpace_left_of_isConnected V, ht, he⟩

end HigherDimensionalClassFieldTheory.Wiesend.TameSequence
