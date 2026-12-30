/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.PrimaryBounds
public import Nyll.ProCGroups.Abelian.FiniteCharacterRange
public import Nyll.ProCGroups.Completion.CompletedCharacters
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Completion
public import Nyll.ClassFieldTheory.HigherDimensional.Density.IntegralDegree

/-! # Discrete characters detected by Frobenius values -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (z : Spec (.of Ω) ⟶ X)

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "T" => AddCircle (1 : ℚ)

variable {p z}

/-- A class field isomorphism extends every rational-circle character
uniquely. The target is discrete and the input need not carry a topology. -/
theorem IsClassFieldTheory.existsUnique_character (h : IsClassFieldTheory p z)
    (χ : ChowZero p →+ T) :
    let _ : TopologicalSpace T := ⊥
    ∃! ψ : Additive G →ₜ+ T, ψ.toAddMonoidHom.comp (reciprocity p z) = χ := by
  intro τ
  have : DiscreteTopology T := ⟨rfl⟩
  have := h.finite
  have := finite_range_of_finite_degree_ker (ChowZero.degree p) χ
  obtain ⟨ψ, hψ⟩ := exists_continuous_factor_of_completion
    (reciprocity p z) h.completionEquiv h.completionEquiv_apply χ
  refine ⟨ψ, hψ, fun φ hφ ↦ ?_⟩
  have hd : DenseRange (reciprocity p z) := h.dense
  apply DFunLike.ext'
  apply hd.equalizer φ.continuous ψ.continuous
  exact funext fun a ↦ DFunLike.congr_fun (hφ.trans hψ.symm) a

/-- For the remaining injectivity question it suffices to interpolate primary
characters on all closed points. Fix any normalization of nonzero degree. -/
theorem HasReciprocityImage.isClassFieldTheory_iff_primary
    (h : HasReciprocityImage p z) {t : ChowZero p} (ht : ChowZero.degree p t ≠ 0) :
    IsClassFieldTheory p z ↔
      ∀ ℓ : ℕ, ℓ.Prime → ∀ χ : ChowZero p →+ T, IsPrimaryCharacter ℓ χ → χ t = 0 →
        let _ : TopologicalSpace T := ⊥
        ∃ ψ : Additive G →ₜ+ T, ∀ x : closedPoints X,
          let := p.finite_residueField_of_closed x
          ψ (Additive.ofMul (closedPointFrobenius z x)) =
            χ (ChowZero.classOf p (ZeroCycle.point x)) := by
  constructor
  · intro H ℓ _ χ _ _ τ
    obtain ⟨ψ, hψ⟩ := (H.existsUnique_character χ).exists
    refine ⟨ψ, fun x ↦ ?_⟩
    intro fin
    rw [← reciprocity_point p z x, ← hψ]
    rfl
  · intro H
    apply h.of_injective
    apply injective_of_continuous_primary_characters (reciprocity p z)
      (ChowZero.degree p) (reciprocity_ker_le_degree_ker p z) ht ⊥
    intro ℓ hℓ χ hχ hχt
    obtain ⟨ψ, hψ⟩ := H ℓ hℓ χ hχ hχt
    refine ⟨ψ, ChowZero.hom_ext p fun x ↦ ?_⟩
    rw [AddMonoidHom.comp_apply, reciprocity_point]
    exact hψ x

end HigherDimensionalClassFieldTheory
