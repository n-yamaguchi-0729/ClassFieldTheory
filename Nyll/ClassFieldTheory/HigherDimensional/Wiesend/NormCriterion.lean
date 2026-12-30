/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CoverTrivialization
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.NormIndex
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # Geometric norm criterion without a proper fibration

The norm quotient is trivial on all points upstairs. It therefore has
a canonical continuous extension to the abelianized fundamental group.
Density upstairs identifies its kernel with the full image of the cover.
-/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsSeparated p]
    (z : Spec (.of Ω) ⟶ X) (W : FiniteEtale X) [ConnectedSpace W.left]

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "N₀" => normSubgroup p W
local notation "Q" => Classes p ⧸ N₀
local notation "ρ" => reciprocity p z

/-- Extension of the quotient by a norm subgroup, including wild
ramification and non-Galois covers of arbitrary smooth varieties. -/
theorem exists_norm_character :
    ∃ ψ : G →ₜ* Multiplicative Q, Function.Surjective ψ ∧
      ∀ a, (ψ (ρ a).toMul).toAdd = QuotientAddGroup.mk' N₀ a := by
  have ho := isOpen_normSubgroup p W
  have := QuotientAddGroup.discreteTopology ho
  by_cases hd : 0 < topologicalKrullDim X
  · have ht := quotient_torsion p N₀ ho (norm_degree_ne_bot p W)
    have h (F : Type u) [Field F] [Finite F] (y : Spec (.of F) ⟶ W.left) :
        QuotientAddGroup.mk' N₀ (fieldClass p (y ≫ W.hom)) = 0 := by
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      let f : W.left ⟶ X := W.hom
      have : IsFiniteEtale f := W.prop
      exact ⟨fieldClass (f ≫ p) y, push_fieldClass (f ≫ p) p f rfl y⟩
    obtain ⟨φ, ⟨hc, he⟩, _⟩ := existsUnique_character_of_lifts p z W ht
      (QuotientAddGroup.mk' N₀) QuotientAddGroup.continuous_mk hd (fun y ↦ h _ y)
    refine ⟨⟨φ.toMultiplicativeRight, hc⟩, ?_, fun a ↦ DFunLike.congr_fun he a⟩
    intro b
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective N₀ b.toAdd
    exact ⟨(ρ a).toMul, Multiplicative.toAdd.injective ((DFunLike.congr_fun he a).trans ha)⟩
  · have hp := projective_of_nonpositive_dim p (le_of_not_gt hd)
    have := isProper_of_isProjectiveMorphism p hp
    have := (norm_index p W (Classical.arbitrary X)).2.1
    exact (projective_geometricSequence p z hp).exists_quotient N₀ ho

variable (y : Spec (.of L) ⟶ W.left)

local notation "uπ" => abelianFundamentalGroupHom (X := W.left) (Y := X) y W.hom z
local notation "R" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom uπ)

/-- The norm group is the full preimage of the abelianized image of
the covering, even without knowing global exactness on the covering. -/
theorem mem_normSubgroup_iff (a : Classes p) :
    a ∈ N₀ ↔ (ρ a).toMul ∈ R := by
  let f : W.left ⟶ X := W.hom
  have : IsFiniteEtale f := W.prop
  have := isIntegral_of_smooth_of_preconnectedSpace (f ≫ p)
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨(reciprocity (f ≫ p) y b).toMul, reciprocity_push (f ≫ p) p f rfl y z b⟩
  · rintro ⟨g, hg⟩
    have := QuotientAddGroup.discreteTopology (isOpen_normSubgroup p W)
    obtain ⟨ψ, _, he⟩ := exists_norm_character p z W
    have h : ψ (uπ g) = 1 := by
      apply (dense_reciprocity (f ≫ p) y).induction_on
        (p := fun t ↦ ψ (uπ t.toMul) = 1) (Additive.ofMul g)
      · exact isClosed_eq (ψ.continuous.comp ((uπ).continuous.comp continuous_toMul))
          continuous_const
      · intro b
        apply Multiplicative.toAdd.injective
        rw [reciprocity_push (f ≫ p) p f rfl y z b, he]
        exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨b, rfl⟩
    change uπ g = (ρ a).toMul at hg
    rw [hg] at h
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' N₀ a = 0
    rw [← he, h]
    rfl

theorem normSubgroup_preimage :
    let U : OpenSubgroup G := ⟨R, isOpen_abelianFundamentalGroupHom_range z
      (show W.left ⟶ X from W.hom) y⟩
    N₀ = (openPreimage ρ U).val := by
  intro U
  ext a
  rw [mem_openPreimage]
  exact mem_normSubgroup_iff p z W y a

/-- Identification of the norm quotient by the reciprocity formula. -/
theorem normSubgroup_quotient :
    ∃ e : Q ≃+ Additive (G ⧸ R), ∀ a,
      e (QuotientAddGroup.mk' N₀ a) =
        Additive.ofMul (QuotientGroup.mk' R (ρ a).toMul) := by
  have := (norm_index p W (Classical.arbitrary X)).2.1
  have : IsClosed (R : Set G) := (isCompact_range (uπ).continuous).isClosed
  have he : N₀ = ((QuotientGroup.mk' R).toAdditive.comp ρ).ker := by
    ext a
    rw [mem_normSubgroup_iff p z W y]
    exact (QuotientGroup.eq_one_iff (N := R) (ρ a).toMul).symm
  exact ⟨quotientEquivOfDense ρ (dense_reciprocity p z) N₀ R he,
    quotientEquivOfDense_mk _ _ _ _ he⟩

end HigherDimensionalClassFieldTheory.Wiesend
