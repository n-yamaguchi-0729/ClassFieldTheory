/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Pencils.FibreCharacter
public import Nyll.ClassFieldTheory.HigherDimensional.Pencils.FrobeniusClass
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFrobeniusBound

/-! # Bounding a primary Chow character on a Frobenius class of a pencil -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve

namespace AlgebraicGeometry.PointedCurveFibration

open HigherDimensionalClassFieldTheory

local notation "T" => AddCircle (1 : ℚ)
local notation "M" => Multiplicative T

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} [IsProper p]
    (F : PointedCurveFibration p) (θ : ChowZero p →+ T)
    (hσ : ∀ (E : Type u) [Field E] [Finite E] (w : Spec (.of E) ⟶ F.W),
      θ (ChowZero.fieldPoint p ((w ≫ F.σ) ≫ F.i)) = 0)

include hσ in
/-- A primary Chow character vanishing on the section has bounded
exponent on every fibre whose parameter has the specified Frobenius
conjugacy class in one finite quotient. This also holds when `ℓ` is
the characteristic of the ground field. -/
theorem exists_primary_bound_quotient {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hθ : IsPrimaryCharacter ℓ θ) :
    ∃ (U : F.W.Opens) (hU : (U : Set F.W).Nonempty) (ha : IsAffineOpen U),
      let F' := F.restrict U hU ha
      let := F'.integralBase
      ∃ d : ℕ, ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (b : Spec (.of Ω) ⟶ F'.W),
        ∃ (Q : Type (u + 1)) (_ : Group Q) (_ : Finite Q) (_ : TopologicalSpace Q)
          (_ : DiscreteTopology Q) (δ : π₁ᵉᵗ(b) →ₜ* Q) (c : Q), Function.Surjective δ ∧
          ∀ (E : Type u) [Field E] [Finite E] (t : Spec (.of E) ⟶ F'.Y) (γ : π₁ᵉᵗ(b)),
            IsFieldFrobenius b (t ≫ F'.π) γ → IsConj c (δ γ) →
              ℓ ^ d • θ (ChowZero.fieldPoint p (t ≫ F'.i)) = 0 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨U, hU, ha, d, h⟩ := exists_frobenius_bound_quotient.{u, 0} F ℓ
  let F' := F.restrict U hU ha
  have := F'.integralBase
  refine ⟨U, hU, ha, d, ?_⟩
  intro Ω _ _ b
  obtain ⟨Q, _, _, _, _, δ, c, hδ, hbound⟩ := h b
  refine ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, δ, c, hδ, ?_⟩
  intro E _ _ t γ hγ hc
  let _ : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  obtain ⟨Y, _, q, _, _, _, _, i, _, r, x, χ, a, hi, hr, _, _, hχ, hv, _, he⟩ :=
    F'.exists_fibre_character θ (F.vanishes_on_restricted_section θ hσ U hU ha) t
  obtain ⟨m, hm⟩ := Curves.exists_primary_pow_on_curve p q (i ≫ F'.i) hℓ hθ
  have hm' (g) : χ g ^ ℓ ^ m = 1 := by
    obtain ⟨y, hy⟩ := hv g
    exact Multiplicative.toAdd.injective
      ((toAdd_pow _ _).trans ((congrArg (ℓ ^ m • ·) hy).trans (hm _)))
  have h1 := (hbound M).arithmetic (L := AlgebraicClosure E)
    (t ≫ F'.π) γ hγ hc q i hi r hr χ hχ m hm' a
  rw [← he, ← toAdd_pow, h1]
  rfl

end AlgebraicGeometry.PointedCurveFibration
