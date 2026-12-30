/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ChowSplitting
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.MainTheorem

/-! # Existence theorem and pointed quotients on ordinary Chow groups -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open CategoryTheory.PreGaloisCategory AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [IsProper p] [IsDominant p] (hX : IsRegular X)

open EtaleFundamentalGroups ProCGroups.Abelian
open scoped FintypeCatDiscrete

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)
    (N : AddSubgroup (IntegerChowZero p))

/-- The pointed action formula for a Chow quotient. It is independent
of both the lift to the fundamental group and the cycle representative. -/
def ChowPointedQuotient (V : FiniteEtale X) [hV : IsGalois V] : Prop :=
  ∃ (v : (fiber z).obj V) (e : (Aut V)ᵐᵒᵖ ≃* Multiplicative (IntegerChowZero p ⧸ N)),
    ∀ (a : IntegerChowZero p) (g : π₁ᵉᵗ(z)), QuotientAddGroup.mk' (realInertia z)
      (Additive.ofMul (TopologicalAbelianization.mk _ g)) = chowReciprocity p z a →
      (e (finiteEtaleGaloisCoverQuotientMonoidHom z V hV v g)).toAdd =
        QuotientAddGroup.mk' N a

include hX

theorem chowPointedQuotient_of_realizes {V : FiniteEtale X} [hV : IsGalois V]
    (h : RealizesQuotient z (reciprocity p z) (N.comap (toChowZero p)) V) :
    ChowPointedQuotient p z N V := by
  obtain ⟨v, e, he⟩ := h
  refine ⟨v, e.trans (chowQuotientEquiv p N).toMultiplicative, ?_⟩
  intro a g hg
  have hs := arithmeticSequence_of_dominant p hX z
  obtain ⟨b, hb⟩ := hs.surjective (Additive.ofMul (TopologicalAbelianization.mk _ g))
  have ha : toChowZero p b = a := hs.chowReciprocity_bijective.1
    ((chowReciprocity_toChowZero p z b).trans ((congrArg _ hb).trans hg))
  change chowQuotientEquiv p N
    (e (finiteEtaleGaloisCoverQuotientMonoidHom z V hV v g)).toAdd = _
  rw [he b g (congrArg Additive.toMul hb.symm), ← ha]
  rfl

/-- Every subgroup of the ordinary Chow group occurs, with no index
or openness assumptions, and determines the real-split cover up to isomorphism. -/
theorem exists_chow_cover :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      SplitsAtRealPoints V.hom ∧ chowNorm p V = N ∧ ChowPointedQuotient p z N V := by
  obtain ⟨V, hV, ha, hv, hq⟩ := exists_abelian_cover p hX z _ (isOpen_chow_comap p N)
  refine ⟨V, hV, ha, (boundary_le_norm_iff_splits p hX V).mp ?_, ?_,
    chowPointedQuotient_of_realizes p hX z N hq⟩
  · rw [hv, ← toChowZero_ker]
    exact fun _ h => AddSubgroup.mem_comap.mpr
      ((AddMonoidHom.mem_ker.mp h).symm ▸ N.zero_mem)
  · exact (toChowZero_norm p V).symm.trans ((congrArg (AddSubgroup.map (toChowZero p))
      hv).trans (AddSubgroup.map_comap_eq_self_of_surjective (toChowZero_surjective p) N))

variable (W : FiniteEtale X) [ConnectedSpace W.left]

/-- The maximal real-split abelian subcover of an arbitrary connected
cover has exactly its Chow norm, including in the presence of real ramification. -/
theorem exists_maximal_chow_subcover :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      SplitsAtRealPoints V.hom ∧ Nonempty (W ⟶ V) ∧ chowNorm p V = chowNorm p W ∧
      (∀ (T : FiniteEtale X) [IsGalois T] [IsMulCommutative (Aut T)],
        SplitsAtRealPoints T.hom → (Nonempty (W ⟶ T) ↔ Nonempty (V ⟶ T))) ∧
      ChowPointedQuotient p z (chowNorm p W) V := by
  obtain ⟨V, hV, ha, hs, he, e⟩ := exists_chow_cover p hX z (chowNorm p W)
  have := connectedSpace_left_of_isConnected V
  refine ⟨V, hV, ha, hs, (hom_iff_chowNorm_le p hX V hs W).mpr he.ge, he, ?_, e⟩
  intro T _ _ ht
  rw [hom_iff_chowNorm_le p hX T ht W, hom_iff_chowNorm_le p hX T ht V, he]

theorem chowNorm_index_dvd_finrank {L : Type u} [Field L] [IsSepClosed L]
    (y : Spec (.of L) ⟶ W.left) :
    Nat.card (IntegerChowZero p ⧸ chowNorm p W) ∣
      W.hom.finrank ((y ≫ W.hom) (IsLocalRing.closedPoint L)) := by
  unfold chowNorm
  rw [← Nat.card_congr (chowNormEquiv p W).toEquiv]
  refine dvd_trans ?_ (norm_index_dvd_finrank p hX W y)
  rw [← AddSubgroup.index_eq_card, ← AddSubgroup.index_eq_card]
  exact AddSubgroup.index_dvd_of_le le_sup_left

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
