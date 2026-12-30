/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.FieldInterpolation

/-! # Interpolation independently of the choice of geometric base point -/

@[expose] public section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X Y Z : Scheme.{u}}
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [IsSeparated p]
    [QuasiCompact p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T]
    (φ : Classes p →+ T) [IsIntegral Y] (i : Y ⟶ X)

local notation "A" y:max => Additive (TopologicalAbelianization π₁ᵉᵗ(y))

/-- Existence of a continuous character with the given point values on a
test scheme. No base point or path is part of this property. -/
def Interpolates : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y),
    ∃ ψ : A y →+ T, Continuous ψ ∧ Matches p φ i ψ

variable {p φ i}

theorem Interpolates.comp (h : Interpolates p φ i) [IsIntegral Z] (g : Z ⟶ Y) :
    Interpolates p φ (g ≫ i) := by
  intro Ω _ _ z
  obtain ⟨ψ, hc, he⟩ := h Ω (z ≫ g)
  exact ⟨_, hc.comp (abelianFundamentalGroupHom z g (z ≫ g)).continuous, he.comp g z⟩

/-- A single geometric base point suffices for interpolation. -/
theorem Matches.interpolates {Ω : Type u} [Field Ω] [IsSepClosed Ω] {y : Spec (.of Ω) ⟶ Y}
    {ψ : A y →+ T} (he : Matches p φ i ψ) (hc : Continuous ψ) :
    Interpolates p φ i := by
  rw [← Category.id_comp i]
  intro L _ _ z
  exact ⟨_, hc.comp (abelianFundamentalGroupHom z (𝟙 Y) y).continuous, he.comp (𝟙 Y) z⟩

omit [IsIntegral Y] in
/-- Interpolation restricts along a morphism factoring through an open. -/
theorem Interpolates.restrict {U : Y.Opens} [IsIntegral U.toScheme]
    (h : Interpolates p φ (U.ι ≫ i)) [IsIntegral Z] (g : Z ⟶ Y)
    (hg : Set.range g ⊆ U) : Interpolates p φ (g ≫ i) := by
  let a := IsOpenImmersion.lift U.ι g (by rwa [Scheme.Opens.range_ι])
  have ha : a ≫ U.ι = g := IsOpenImmersion.lift_fac _ _ _
  rw [← ha, Category.assoc]
  exact h.comp a

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
