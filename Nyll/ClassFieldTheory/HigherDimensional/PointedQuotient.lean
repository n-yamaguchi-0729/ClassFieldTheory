/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.CorrespondenceExtension
public import Nyll.EtaleFundamentalGroups.GaloisCovers.AbelianRealization

/-! # Pointed deck quotients attached to reciprocity maps -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups.Abelian EtaleFundamentalGroups
open scoped FintypeCatDiscrete

namespace HigherDimensionalClassFieldTheory

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X : Scheme.{u}} [ConnectedSpace X]
    (x : Spec (.of Ω) ⟶ X) {A : Type v} [AddCommGroup A]
    (ρ : A →+ Additive (TopologicalAbelianization π₁ᵉᵗ(x))) (N : AddSubgroup A)

/-- An identification of the deck group with the specified quotient,
induced by reciprocity at a point of the fibre over the base point. -/
def RealizesQuotient (V : FiniteEtale X) [hV : IsGalois V] : Prop :=
  ∃ (v : (fiber x).obj V) (e : (Aut V)ᵐᵒᵖ ≃* Multiplicative (A ⧸ N)),
    ∀ (a : A) (g : π₁ᵉᵗ(x)), TopologicalAbelianization.mk _ g =
      (ρ a).toMul →
      (e (finiteEtaleGaloisCoverQuotientMonoidHom x V hV v g)).toAdd =
        QuotientAddGroup.mk' N a

local notation "B" => TopologicalAbelianization π₁ᵉᵗ(x)

/-- A dense reciprocity map and an open subgroup correspondence
produce a pointed Galois cover with the specified preimage at every lift. -/
theorem exists_pointed_deck_quotient [TopologicalSpace A] [IsTopologicalAddGroup A]
    (hρ : Continuous ρ) (hd : DenseRange ρ) (h : Corresponds ρ N) :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      (∀ {L : Type u} [Field L] [IsSepClosed L] (y : Spec (.of L) ⟶ V.left) (a : A),
        a ∈ N ↔ (ρ a).toMul ∈ (abelianFundamentalGroupHom (Y := X) y V.hom x).toMonoidHom.range) ∧
      RealizesQuotient x ρ N V := by
  have ho : IsOpen (N : Set (A)) := by
    obtain ⟨U, he, _⟩ := h.1
    rw [← he]
    exact U.isOpen.preimage hρ
  have := QuotientAddGroup.discreteTopology ho
  have := h.2
  let T := Multiplicative (A ⧸ N)
  have : Finite T := Finite.of_injective Multiplicative.toAdd Multiplicative.toAdd.injective
  obtain ⟨ψ, hc, hs, he'⟩ := h.exists_quotient hd
  let φ : B →ₜ* T := ⟨ψ.toMultiplicativeRight, hc⟩
  have hφ : Function.Surjective φ := fun b ↦ by
    obtain ⟨a, ha⟩ := hs b.toAdd
    exact ⟨a.toMul, Multiplicative.toAdd.injective ha⟩
  have he (a : A) : (φ (ρ a).toMul).toAdd = QuotientAddGroup.mk' N a :=
    DFunLike.congr_fun he' a
  let u := φ.comp (TopologicalAbelianization.mkₜ π₁ᵉᵗ(x))
  have hu : Function.Surjective u := hφ.comp (TopologicalAbelianization.surjective_mk _)
  obtain ⟨V, hV, hc, v, e, hq, hr⟩ := exists_abelianCover_quotient_range x T u hu
  refine ⟨V, hV, hc, ?_, v, e, ?_⟩
  · intro L _ _ y a
    have hl : TopologicalAbelianization.lift u = φ := by
      apply TopologicalAbelianization.hom_ext
      intro g
      rfl
    rw [hr y, hl, MonoidHom.mem_ker]
    symm
    change (φ (ρ a).toMul).toAdd = 0 ↔ a ∈ N
    rw [he]
    exact QuotientAddGroup.eq_zero_iff a
  · intro a g hg
    have hq' : e (finiteEtaleGaloisCoverQuotientMonoidHom x V hV v g) =
        φ (TopologicalAbelianization.mk _ g) := DFunLike.congr_fun hq g
    rw [hq', hg, he]

end HigherDimensionalClassFieldTheory
