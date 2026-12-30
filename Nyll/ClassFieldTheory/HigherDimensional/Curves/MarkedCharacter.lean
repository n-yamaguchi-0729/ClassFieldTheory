/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Characters.Frobenius
public import Nyll.ClassFieldTheory.HigherDimensional.Curves.ClassFieldTheory
public import Nyll.AlgebraicCurves.Models.ZeroCycles.FiniteFieldClass
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FrobeniusStabilizer

/-! # Arithmetic characters of pointed smooth proper curves -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve

namespace HigherDimensionalClassFieldTheory.Curves

attribute [local instance] IsVariety.toIsIntegral

local notation "T" => AddCircle (1 : ℚ)
local notation "M" => Multiplicative T

variable {k E : Type u} [Field k] [Field E] [Finite E] {X Y : Scheme.{u}}

/-- On a pointed smooth proper curve, a Chow character from the ambient
scheme that vanishes at the marked point defines an arithmetic character
trivial on the section. All its values come from the Chow group of the
curve, and every rational point is evaluated by the ambient character. -/
theorem exists_marked_character
    (p : X ⟶ Spec (.of k)) [IsProper p] (q : Y ⟶ Spec (.of E))
    [IsCurve E q] [IsProper q] [SmoothOfRelativeDimension 1 q]
    (j : Y ⟶ X) [IsProper j] (r : Spec (.of E) ⟶ Y)
    (θ : ChowZero p →+ T) (hr : θ (ChowZero.fieldPoint p (r ≫ j)) = 0)
    (L : Type u) [Field L] [Algebra E L] [IsSepClosure E L] [IsSepClosed L] :
    let _ : TopologicalSpace T := ⊥
    let z := ξ E L ≫ r
    ∃ χ : π₁ᵉᵗ(z) →ₜ* M, χ.comp (fundamentalGroupHom r (ξ E L)) = 1 ∧
      (∀ a, ∃ b, (χ a).toAdd = θ (ChowZero.intrinsicPush q p j b)) ∧
      ∀ (x : Spec (.of E) ⟶ Y) (a : π₁ᵉᵗ(z)), IsFieldFrobenius z x a →
        (χ a).toAdd = θ (ChowZero.fieldPoint p (x ≫ j)) := by
  intro τ z
  have : DiscreteTopology T := ⟨rfl⟩
  let φ := θ.comp (ChowZero.intrinsicPush q p j)
  have h := isClassFieldTheory q z
  let χ : π₁ᵉᵗ(z) →ₜ* M := ⟨h.piCharacter φ, h.continuous_piCharacter φ⟩
  have he (x : Spec (.of E) ⟶ Y) (a : π₁ᵉᵗ(z)) (ha : IsFieldFrobenius z x a) :
      (χ a).toAdd = θ (ChowZero.fieldPoint p (x ≫ j)) := by
    change (h.piCharacter φ a).toAdd = _
    rw [h.piCharacter_frobenius φ ha]
    exact congrArg θ (ChowZero.intrinsicPush_fieldPoint q p j x)
  refine ⟨χ, comp_eq_one_of_fieldFrobenius r L χ ?_, ?_, he⟩
  · intro a ha
    exact Multiplicative.toAdd.injective ((he r a ha).trans hr)
  · intro a
    have ha : (χ a).toAdd ∈ (h.character φ).range :=
      ⟨Additive.ofMul (TopologicalAbelianization.mk _ a), rfl⟩
    rw [h.range_character] at ha
    obtain ⟨b, hb⟩ := ha
    exact ⟨b, hb.symm⟩

/-- If the curve carries a primary character, a single power of the
prime suffices for the values on that curve. -/
theorem exists_primary_pow_on_curve
    (p : X ⟶ Spec (.of k)) [IsProper p] (q : Y ⟶ Spec (.of E))
    [IsCurve E q] [IsProper q] [SmoothOfRelativeDimension 1 q]
    (j : Y ⟶ X) [IsProper j] {θ : ChowZero p →+ T} {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hθ : IsPrimaryCharacter ℓ θ) :
    ∃ m : ℕ, ∀ b, ℓ ^ m • θ (ChowZero.intrinsicPush q p j b) = 0 := by
  let φ := θ.comp (ChowZero.intrinsicPush q p j)
  have hφ : IsPrimaryCharacter ℓ φ := fun a ↦ hθ (ChowZero.intrinsicPush q p j a)
  have := finite_degreeZero q
  have : Finite (Set.range φ) := finite_range_of_finite_degree_ker (ChowZero.degree q) φ
  exact (hφ.finite_range_iff hℓ).mp (Set.toFinite (Set.range φ))

end HigherDimensionalClassFieldTheory.Curves
