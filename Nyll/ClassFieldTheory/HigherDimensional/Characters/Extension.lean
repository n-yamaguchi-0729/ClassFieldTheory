/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Characters.Basic

/-! # The character attached to a Chow group character -/

@[expose] public section

noncomputable section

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

namespace IsClassFieldTheory

variable {p z} (h : IsClassFieldTheory p z) (χ : ChowZero p →+ T)

/-- The discrete character corresponding to a character of the Chow group. -/
def character : Additive G →+ T :=
  let _ : TopologicalSpace T := ⊥
  (h.existsUnique_character χ).exists.choose.toAddMonoidHom

/-- The corresponding character has open kernel. -/
theorem continuous_character : @Continuous (Additive G) T _ ⊥ (h.character χ) :=
  let _ : TopologicalSpace T := ⊥
  (h.existsUnique_character χ).exists.choose.continuous

/-- Evaluation on the reciprocity map recovers the original character. -/
@[simp]
theorem character_reciprocity (a : ChowZero p) : h.character χ (reciprocity p z a) = χ a :=
  let _ : TopologicalSpace T := ⊥
  DFunLike.congr_fun (h.existsUnique_character χ).exists.choose_spec a

/-- The character is uniquely determined by its values on closed points. -/
theorem character_ext {ψ : Additive G →+ T} (hc : @Continuous (Additive G) T _ ⊥ ψ)
    (he : ∀ x : closedPoints X,
      let := p.finite_residueField_of_closed x
      ψ (Additive.ofMul (closedPointFrobenius z x)) = χ (ChowZero.classOf p (ZeroCycle.point x))) :
    ψ = h.character χ := by
  let : TopologicalSpace T := ⊥
  let φ : Additive G →ₜ+ T := ⟨ψ, hc⟩
  have hv : φ.toAddMonoidHom.comp (reciprocity p z) = χ := by
    apply ChowZero.hom_ext p
    intro x
    rw [AddMonoidHom.comp_apply, reciprocity_point]
    exact he x
  exact congrArg ContinuousAddMonoidHom.toAddMonoidHom
    ((h.existsUnique_character χ).unique hv (h.existsUnique_character χ).exists.choose_spec)

/-- Every value of the continuous character is already attained on the Chow group. -/
theorem range_character : (h.character χ).range = χ.range := by
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  have hd : DenseRange (reciprocity p z) := h.dense
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    refine hd.induction_on g ((isClosed_discrete (s := (χ.range : Set T))).preimage
      (h.continuous_character χ)) ?_
    intro a
    exact ⟨a, (h.character_reciprocity χ a).symm⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨reciprocity p z a, h.character_reciprocity χ a⟩

/-- An extension of a primary character remains primary. -/
theorem isPrimary_character {ℓ : ℕ} (hχ : IsPrimaryCharacter ℓ χ) :
    IsPrimaryCharacter ℓ (h.character χ) := by
  intro g
  have hg : h.character χ g ∈ χ.range := by
    rw [← h.range_character χ]
    exact ⟨g, rfl⟩
  obtain ⟨a, ha⟩ := hg
  rw [← ha]
  exact hχ a

end IsClassFieldTheory

end HigherDimensionalClassFieldTheory
