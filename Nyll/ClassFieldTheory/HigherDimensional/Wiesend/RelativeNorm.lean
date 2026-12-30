/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeCover
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeReciprocity

/-! # The deck group of the maximal abelian subcover of a relatively tame cover -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X S : Scheme.{u}}

section

variable (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (b : X ⟶ S) (W : FiniteEtale X)

/-- The actual pushforward on relative tame classes. -/
def relativeNorm : AddSubgroup (RelativeClasses p b) :=
  (relativePush (W.hom ≫ p) (W.hom ≫ b) p b W.hom rfl rfl).range

theorem relativeNorm_eq :
    relativeNorm p b W = (normSubgroup p W).map (relativeQuotient p b) := by
  ext a
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨x, rfl⟩ := surjective_relativeQuotient (W.hom ≫ p) (W.hom ≫ b) c
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨relativeQuotient (W.hom ≫ p) (W.hom ≫ b) c, rfl⟩

end

variable [IsIntegral X] {p : X ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [IsSeparated p]
    {b : X ⟶ S} (z : Spec (.of Ω) ⟶ X) {W : FiniteEtale X} [ConnectedSpace W.left]

theorem RelativeTameCover.comap_norm (h : RelativeTameCover p b W) :
    (relativeNorm p b W).comap (relativeQuotient p b) = normSubgroup p W := by
  rw [relativeNorm_eq, AddSubgroup.comap_map_eq_self]
  rw [relativeQuotient_ker]
  exact h.wild_le

/-- The pointed identification for the relative tame quotient. The formula
holds for every lift through the relative tame abelianization. -/
def RelativePointedQuotient (N : AddSubgroup (RelativeClasses p b)) (V : FiniteEtale X)
    [hV : IsGalois V] : Prop :=
  ∃ (v : (fiber z).obj V) (e : (Aut V)ᵐᵒᵖ ≃* Multiplicative (RelativeClasses p b ⧸ N)),
    ∀ (a : RelativeClasses p b) (g : π₁ᵉᵗ(z)),
      toRelative p b z (TopologicalAbelianization.mk _ g) =
        (relativeReciprocity p b z a).toMul →
      (e (finiteEtaleGaloisCoverQuotientMonoidHom z V hV v g)).toAdd =
        QuotientAddGroup.mk' N a

variable {V : FiniteEtale X} [hV : IsGalois V] [IsMulCommutative (Aut V)]

theorem RelativeTameCover.index (h : RelativeTameCover p b W) (x : X) :
    Finite (RelativeClasses p b ⧸ relativeNorm p b W) ∧
      Nat.card (RelativeClasses p b ⧸ relativeNorm p b W) ∣ W.hom.finrank x := by
  obtain ⟨_, hf, hi⟩ := norm_index p W x
  rw [relativeNorm_eq]
  let i := QuotientAddGroup.quotientQuotientEquivQuotient _ _ h.wild_le
  exact ⟨Finite.of_injective i i.injective, (Nat.card_congr i.toEquiv).symm ▸ hi⟩

/-- A relatively tame abelian cover only sees the relative tame abelianization. -/
theorem RelativeTameCover.deck_eq (h : RelativeTameCover p b V) (v : (fiber z).obj V)
    {g g' : π₁ᵉᵗ(z)} (he : toRelative p b z (TopologicalAbelianization.mk _ g) =
      toRelative p b z (TopologicalAbelianization.mk _ g')) :
    finiteEtaleGaloisCoverQuotientMonoidHom z V hV v g =
      finiteEtaleGaloisCoverQuotientMonoidHom z V hV v g' := by
  have : ConnectedSpace V.left := connectedSpace_left_of_isConnected V
  let y := (V.left.algClosedPoint (Classical.arbitrary V.left)).hom
  let f := abelianFundamentalGroupHom (Y := X) y V.hom z
  have hk : Additive.ofMul (TopologicalAbelianization.mk _ (g / g')) ∈ relativeMonodromy p b z := by
    rw [← toRelative_eq_one_iff, map_div, map_div, div_eq_one, he]
  rw [relativeMonodromy_eq] at hk
  rw [← div_eq_one, ← map_div, ← MonoidHom.mem_ker,
    finiteEtaleGaloisCoverQuotientMonoidHom_ker,
    ← abelianCover_comap_range_eq_stabilizer z V y v]
  let R : Set (TopologicalAbelianization π₁ᵉᵗ(z)) := f.toMonoidHom.range
  have hc : IsClosed R := (isCompact_range f.continuous).isClosed
  refine closure_minimal (s := ((relativeWild p b).map (reciprocity p z) :
    Set (Additive (TopologicalAbelianization π₁ᵉᵗ(z)))))
    (t := Additive.toMul ⁻¹' R) ?_ (hc.preimage continuous_toMul) hk
  rintro _ ⟨a, ha, rfl⟩
  exact (mem_normSubgroup_iff p z V y a).mp (h.wild_le ha)

/-- The maximal abelian subcover is itself relatively tame. Its deck group is
the relative norm quotient, also for non-Galois covers. -/
theorem RelativeTameCover.maximal_subcover (h : RelativeTameCover p b W) :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      RelativeTameCover p b V ∧ Nonempty (W ⟶ V) ∧ relativeNorm p b V = relativeNorm p b W ∧
      (∀ (T : FiniteEtale X) [IsGalois T] [IsMulCommutative (Aut T)],
        Nonempty (W ⟶ T) ↔ Nonempty (V ⟶ T)) ∧
        RelativePointedQuotient z (relativeNorm p b W) V := by
  obtain ⟨V, hV, _, ⟨f⟩, hn, hm, v, e, he⟩ := exists_maximal_abelian_norm_subcover (p := p) z W
  have ht := h.of_hom f
  refine ⟨V, hV, inferInstance, ht, ⟨f⟩, ?_, hm, ?_⟩
  · rw [relativeNorm_eq, relativeNorm_eq, hn]
  rw [relativeNorm_eq]
  let i := QuotientAddGroup.quotientQuotientEquivQuotient _ _ h.wild_le
  refine ⟨v, e.trans i.symm.toMultiplicative, ?_⟩
  intro a g hg
  obtain ⟨c, rfl⟩ := surjective_relativeQuotient p b a
  obtain ⟨g', hg'⟩ := TopologicalAbelianization.surjective_mk _ (reciprocity p z c).toMul
  have hd : toRelative p b z (TopologicalAbelianization.mk _ g) =
      toRelative p b z (TopologicalAbelianization.mk _ g') := by
    rw [hg']
    exact hg
  rw [ht.deck_eq z v hd]
  change i.symm (e _).toAdd = _
  rw [he c g' hg']
  rfl

end HigherDimensionalClassFieldTheory.Wiesend
