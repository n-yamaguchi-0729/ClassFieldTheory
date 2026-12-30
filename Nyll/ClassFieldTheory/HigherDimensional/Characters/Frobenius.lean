/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.FieldPoint
public import Nyll.EtaleFundamentalGroups.Frobenius.Elements
public import Nyll.ClassFieldTheory.HigherDimensional.Characters.Extension

/-! # Values of a Chow character on the full fundamental group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)} [IsProper p]
    {z : Spec (.of Ω) ⟶ X}

local notation "T" => AddCircle (1 : ℚ)
local notation "M" => Multiplicative T

namespace IsClassFieldTheory

variable (h : IsClassFieldTheory p z) (χ : ChowZero p →+ T)

/-- Pull a Chow character up to the full, possibly nonabelian, fundamental group. -/
def piCharacter : π₁ᵉᵗ(z) →* M :=
  (h.character χ).toMultiplicativeRight.comp (TopologicalAbelianization.mk _)

/-- The character on the full fundamental group is locally constant. -/
theorem continuous_piCharacter : @Continuous π₁ᵉᵗ(z) M _ ⊥ (h.piCharacter χ) := by
  let : TopologicalSpace T := ⊥
  have hc : Continuous (fun g : π₁ᵉᵗ(z) ↦ Additive.ofMul (TopologicalAbelianization.mk _ g)) :=
    (TopologicalAbelianization.mkₜ _).continuous
  exact (h.continuous_character χ).comp hc

/-- Evaluation depends only on the underlying field-valued point, including
the multiplicity when the field of definition exceeds the residue field. -/
theorem piCharacter_frobenius {E : Type u} [Field E] [Finite E] {x : Spec (.of E) ⟶ X}
    {g : π₁ᵉᵗ(z)} (hg : IsFieldFrobenius z x g) :
    (h.piCharacter χ g).toAdd = χ (ChowZero.fieldPoint p x) := by
  change h.character χ (Additive.ofMul (TopologicalAbelianization.mk _ g)) = _
  rw [hg.abelian, ← reciprocity_fieldPoint p z x, character_reciprocity]

end IsClassFieldTheory

end HigherDimensionalClassFieldTheory
