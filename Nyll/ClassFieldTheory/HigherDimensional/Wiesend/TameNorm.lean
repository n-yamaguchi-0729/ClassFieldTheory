/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameCover
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameMap
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameReciprocity

/-! # The deck group of the maximal abelian subcover of a tame cover -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}}

section

variable (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (W : FiniteEtale X)

/-- The image of the pushforward on tame classes. -/
def tameNorm : AddSubgroup (TameClasses p) :=
  (tameMap (W.hom ≫ p) p W.hom rfl).range

theorem tameNorm_eq :
    tameNorm p W = (normSubgroup p W).map (tameQuotient p) := by
  let f : W.left ⟶ X := W.hom
  have : IsFiniteEtale f := W.prop
  have := LocallyOfFiniteType.jacobsonSpace p
  have he : (tameMap (f ≫ p) p f rfl).comp (tameQuotient (f ≫ p)) =
      (tameQuotient p).comp (push (f ≫ p) p f rfl) := by
    apply continuous_hom_ext (f ≫ p)
      ((continuous_of_discreteTopology (f := tameMap (f ≫ p) p f rfl)).comp
        (continuous_tameQuotient (f ≫ p)))
      ((continuous_tameQuotient p).comp (continuous_push (f ≫ p) p f rfl))
    intro x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, tameMap_cycles, push_cycles]
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨c, rfl⟩ := surjective_tameQuotient (f ≫ p) a
    exact ⟨_, ⟨c, rfl⟩, (DFunLike.congr_fun he c).symm⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨tameQuotient (f ≫ p) c, DFunLike.congr_fun he c⟩

end

variable [IsIntegral X] {p : X ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [IsSeparated p]
    (z : Spec (.of Ω) ⟶ X) {W : FiniteEtale X} [ConnectedSpace W.left]

theorem TameCover.comap_norm (h : TameCover p W) :
    (tameNorm p W).comap (tameQuotient p) = normSubgroup p W := by
  rw [tameNorm_eq, AddSubgroup.comap_map_eq_self]
  rw [tameQuotient_ker]
  exact h.wild_le

/-- The pointed identification for the tame quotient. The formula
holds for every lift through the tame abelianization. -/
def TamePointedQuotient (N : AddSubgroup (TameClasses p)) (V : FiniteEtale X)
    [hV : IsGalois V] : Prop :=
  ∃ (v : (fiber z).obj V) (e : (Aut V)ᵐᵒᵖ ≃* Multiplicative (TameClasses p ⧸ N)),
    ∀ (a : TameClasses p) (g : π₁ᵉᵗ(z)), toTame p z (TopologicalAbelianization.mk _ g) =
      (tameReciprocity p z a).toMul →
      (e (finiteEtaleGaloisCoverQuotientMonoidHom z V hV v g)).toAdd =
        QuotientAddGroup.mk' N a

variable {V : FiniteEtale X} [hV : IsGalois V] [IsMulCommutative (Aut V)]

theorem TameCover.index (h : TameCover p W) (x : X) :
    Finite (TameClasses p ⧸ tameNorm p W) ∧
      Nat.card (TameClasses p ⧸ tameNorm p W) ∣ W.hom.finrank x := by
  obtain ⟨_, hf, hi⟩ := norm_index p W x
  rw [tameNorm_eq]
  let i := QuotientAddGroup.quotientQuotientEquivQuotient _ _ h.wild_le
  exact ⟨Finite.of_injective i i.injective, (Nat.card_congr i.toEquiv).symm ▸ hi⟩

/-- A tame abelian cover only sees the tame abelianization. -/
theorem TameCover.deck_eq (h : TameCover p V) (v : (fiber z).obj V)
    {g g' : π₁ᵉᵗ(z)} (he : toTame p z (TopologicalAbelianization.mk _ g) =
      toTame p z (TopologicalAbelianization.mk _ g')) :
    finiteEtaleGaloisCoverQuotientMonoidHom z V hV v g =
      finiteEtaleGaloisCoverQuotientMonoidHom z V hV v g' := by
  have : ConnectedSpace V.left := connectedSpace_left_of_isConnected V
  let y := (V.left.algClosedPoint (Classical.arbitrary V.left)).hom
  let f := abelianFundamentalGroupHom (Y := X) y V.hom z
  have hk : Additive.ofMul (TopologicalAbelianization.mk _ (g / g')) ∈ wildMonodromy p z := by
    rw [← toTame_eq_one_iff, map_div, map_div, div_eq_one, he]
  rw [wildMonodromy_eq] at hk
  rw [← div_eq_one, ← map_div, ← MonoidHom.mem_ker,
    finiteEtaleGaloisCoverQuotientMonoidHom_ker,
    ← abelianCover_comap_range_eq_stabilizer z V y v]
  let R : Set (TopologicalAbelianization π₁ᵉᵗ(z)) := f.toMonoidHom.range
  have hc : IsClosed R := (isCompact_range f.continuous).isClosed
  refine closure_minimal (s := ((wildSubgroup p).map (reciprocity p z) :
    Set (Additive (TopologicalAbelianization π₁ᵉᵗ(z)))))
    (t := Additive.toMul ⁻¹' R) ?_ (hc.preimage continuous_toMul) hk
  rintro _ ⟨a, ha, rfl⟩
  exact (mem_normSubgroup_iff p z V y a).mp (h.wild_le ha)

/-- The maximal abelian subcover is itself tame. Its deck group is
the tame norm quotient, also for non-Galois covers. -/
theorem TameCover.maximal_subcover (h : TameCover p W) :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      TameCover p V ∧ Nonempty (W ⟶ V) ∧ tameNorm p V = tameNorm p W ∧
      (∀ (T : FiniteEtale X) [IsGalois T] [IsMulCommutative (Aut T)],
        Nonempty (W ⟶ T) ↔ Nonempty (V ⟶ T)) ∧ TamePointedQuotient z (tameNorm p W) V := by
  obtain ⟨V, hV, _, ⟨f⟩, hn, hm, v, e, he⟩ := exists_maximal_abelian_norm_subcover (p := p) z W
  have ht := h.of_hom f
  refine ⟨V, hV, inferInstance, ht, ⟨f⟩, ?_, hm, ?_⟩
  · rw [tameNorm_eq, tameNorm_eq, hn]
  rw [tameNorm_eq]
  let i := QuotientAddGroup.quotientQuotientEquivQuotient _ _ h.wild_le
  refine ⟨v, e.trans i.symm.toMultiplicative, ?_⟩
  intro a g hg
  obtain ⟨b, rfl⟩ := surjective_tameQuotient p a
  obtain ⟨g', hg'⟩ := TopologicalAbelianization.surjective_mk _ (reciprocity p z b).toMul
  have hd : toTame p z (TopologicalAbelianization.mk _ g) =
      toTame p z (TopologicalAbelianization.mk _ g') := by
    rw [hg']
    exact hg
  rw [ht.deck_eq z v hd]
  change i.symm (e _).toAdd = _
  rw [he b g' hg']
  rfl

end HigherDimensionalClassFieldTheory.Wiesend
