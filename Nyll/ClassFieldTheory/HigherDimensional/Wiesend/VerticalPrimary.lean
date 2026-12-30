/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.UniformVertical

/-! # Étale triviality on an open family with unramified fibre characters -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X S A : Scheme.{u}} [IsIntegral S]
    (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (θ : Classes (j ≫ f ≫ r) →+ T) (hθ : Continuous θ)
    (hu : VerticalUnits (j ≫ f ≫ r) θ (j ≫ f))
    (hσ : ∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S),
      θ (fieldClass (j ≫ f ≫ r) (w ≫ s)) = 0)

include hs ht hθ hu hσ in
/-- The uniform geometric cover may be constructed after shrinking the
base. Its restriction to the open family kills the character. -/
theorem etaleTrivial_of_bounded_vertical (n : ℕ) [NeZero n] (hn : ∀ a, n • θ a = 0) :
    EtaleTrivial (j ≫ f ≫ r) θ := by
  obtain ⟨D, a, hD, he, _, hk⟩ := uniformVertical_bounded r f j s hs ht n
  exact ⟨D, a, hD, he, hk θ hθ hu hσ hn⟩

include hs ht hθ hu hσ in
/-- The exponent bound comes from the compactified family, without
any extension hypothesis on the total space of the family. -/
theorem etaleTrivial_of_vertical_primary {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • θ a = 0) : EtaleTrivial (j ≫ f ≫ r) θ := by
  obtain ⟨D, a, hD, he, _, hk⟩ := uniformVertical_primary r f j s hs ht hℓ
  exact ⟨D, a, hD, he, hk θ hθ hu hσ hp⟩

end HigherDimensionalClassFieldTheory.Wiesend
