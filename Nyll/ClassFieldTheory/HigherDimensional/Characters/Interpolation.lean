/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Characters.Frobenius

/-! # Interpolation by continuous characters of the full fundamental group -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)} [IsProper p]
    {z : Spec (.of Ω) ⟶ X}

local notation "T" => AddCircle (1 : ℚ)
local notation "M" => Multiplicative T

/-- A discrete character of the full fundamental group interpolating the
finite-field-valued points factors through the reciprocity map. -/
theorem exists_character_of_interpolation {χ : ChowZero p →+ T}
    (φ : π₁ᵉᵗ(z) →* M) (hc : @Continuous π₁ᵉᵗ(z) M _ ⊥ φ)
    (he : ∀ {E : Type u} [Field E] [Finite E] {x : Spec (.of E) ⟶ X}
      {g : π₁ᵉᵗ(z)}, IsFieldFrobenius z x g → (φ g).toAdd = χ (ChowZero.fieldPoint p x)) :
    let _ : TopologicalSpace T := ⊥
    ∃ ψ : Additive (TopologicalAbelianization π₁ᵉᵗ(z)) →ₜ+ T,
      ψ.toAddMonoidHom.comp (reciprocity p z) = χ := by
  intro τ
  have : DiscreteTopology T := ⟨rfl⟩
  let f : π₁ᵉᵗ(z) →ₜ* M := ⟨φ, hc⟩
  let α := TopologicalAbelianization.lift f
  let ψ : Additive (TopologicalAbelianization π₁ᵉᵗ(z)) →ₜ+ T :=
    ⟨α.toMonoidHom.toAdditiveLeft, α.continuous⟩
  refine ⟨ψ, ChowZero.hom_ext_fieldPoint p ?_⟩
  intro E _ _ x
  obtain ⟨g, hg⟩ := exists_fieldFrobenius z x
  rw [AddMonoidHom.comp_apply, reciprocity_fieldPoint, ← hg.abelian]
  exact he hg

end HigherDimensionalClassFieldTheory
