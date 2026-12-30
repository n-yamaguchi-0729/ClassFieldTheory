/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.RelativeNorm

/-! # Existence and pointed reciprocity over an arithmetic base -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open CategoryTheory.PreGaloisCategory AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

variable {X R : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (g : X ⟶ R)

local notation "A" => RelativeClasses p g
local notation "q" => relativeQuotient p g

open EtaleFundamentalGroups
open scoped FintypeCatDiscrete

variable [IsIntegral X] [IsDominant p] (hX : IsRegular X)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)
    (N : AddSubgroup (RelativeClasses p g))

/-- The action formula holds for every lift to the ordinary fundamental
group of a relative tame reciprocity element. -/
def RelativePointedQuotient (V : FiniteEtale X) [hV : IsGalois V] : Prop :=
  ∃ (v : (fiber z).obj V) (e : (Aut V)ᵐᵒᵖ ≃* Multiplicative (A ⧸ N)),
    ∀ (a : A) (γ : π₁ᵉᵗ(z)), QuotientAddGroup.mk' (wildMonodromy p g z)
      (Additive.ofMul (TopologicalAbelianization.mk _ γ)) = relativeReciprocity p g z a →
      (e (finiteEtaleGaloisCoverQuotientMonoidHom z V hV v γ)).toAdd =
        QuotientAddGroup.mk' N a

include hX

theorem relativePointedQuotient_of_realizes {V : FiniteEtale X} [hV : IsGalois V]
    (ho : IsOpen (N : Set A)) (h : RealizesQuotient z (reciprocity p z) (N.comap q) V) :
    RelativePointedQuotient p g z N V := by
  obtain ⟨v, e, he⟩ := h
  refine ⟨v, e.trans (relativeQuotientEquiv p g N).toMultiplicative, ?_⟩
  intro a γ hγ
  have hs := arithmeticSequence_of_dominant p hX z
  obtain ⟨b, hb⟩ := hs.surjective (Additive.ofMul (TopologicalAbelianization.mk _ γ))
  have ha : q b - a ∈ N := by
    have hd : AddSubgroup.connectedComponentOfZero A ≤ N :=
      IsClopen.connectedComponent_subset ⟨N.isClosed_of_isOpen ho, ho⟩ N.zero_mem
    rw [← (hs.relative g).kernel] at hd
    apply hd
    rw [AddMonoidHom.mem_ker, map_sub, relativeReciprocity_mk, hb, hγ, sub_self]
  change relativeQuotientEquiv p g N
    (e (finiteEtaleGaloisCoverQuotientMonoidHom z V hV v γ)).toAdd = _
  rw [he b γ (congrArg Additive.toMul hb.symm)]
  change QuotientAddGroup.mk' N (q b) = QuotientAddGroup.mk' N a
  rw [← sub_eq_zero, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ha

variable (hR : HasNumberModel R)
include hR

/-- Existence of a tame abelian cover for every open subgroup of
the relative class group. -/
theorem exists_relative_cover (ho : IsOpen (N : Set A)) :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      TameCover p g V ∧ relativeNorm p g hR V = N ∧ RelativePointedQuotient p g z N V := by
  obtain ⟨V, hV, ha, hv, hq⟩ := exists_abelian_cover p hX z (N.comap q)
    (ho.preimage (continuous_relativeQuotient p g))
  refine ⟨V, hV, ha, (tameCover_iff_wild_le p g V hX).mpr ?_, ?_,
    relativePointedQuotient_of_realizes p g hX z N ho hq⟩
  · rw [hv]
    exact (relativeQuotient_ker p g).ge.trans (N.ker_le_comap _)
  · rw [relativeNorm_eq, hv,
      AddSubgroup.map_comap_eq_self_of_surjective (surjective_relativeQuotient p g)]

theorem relativeNorm_iff :
    (∃ W : FiniteEtale X, ConnectedSpace W.left ∧ TameCover p g W ∧
      relativeNorm p g hR W = N) ↔ IsOpen (N : Set A) := by
  constructor
  · rintro ⟨W, _, _, rfl⟩
    exact isOpen_relativeNorm p g hR W
  · intro ho
    let x := X.algClosedPointHom (Classical.arbitrary X)
    obtain ⟨V, _, _, ht, he, -⟩ := exists_relative_cover p g hX x N hR ho
    exact ⟨V, connectedSpace_left_of_isConnected V, ht, he⟩

/-- The maximal abelian subcover remains tame and has exactly the
given cover's norm subgroup. The deck group is identified by reciprocity. -/
theorem TameCover.maximal_subcover {W : FiniteEtale X} [ConnectedSpace W.left]
    (h : TameCover p g W) :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      TameCover p g V ∧ Nonempty (W ⟶ V) ∧ relativeNorm p g hR V = relativeNorm p g hR W ∧
      (∀ (T : FiniteEtale X) [IsGalois T] [IsMulCommutative (Aut T)],
        Nonempty (W ⟶ T) ↔ Nonempty (V ⟶ T)) ∧
      RelativePointedQuotient p g z (relativeNorm p g hR W) V := by
  obtain ⟨V, hV, ha, ⟨f⟩, he, hm, hq⟩ := exists_maximal_abelian_norm_subcover p hX z W
  refine ⟨V, hV, ha, h.of_hom p g f, ⟨f⟩, ?_, hm, ?_⟩
  · rw [relativeNorm_eq, relativeNorm_eq, he]
  apply relativePointedQuotient_of_realizes p g hX z _ (isOpen_relativeNorm p g hR W)
  rwa [TameCover.comap_norm p g hR hX h]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
