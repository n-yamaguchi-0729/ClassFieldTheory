/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Pencils.FibreCharacter
public import Nyll.ClassFieldTheory.HigherDimensional.Pencils.TrivializingCover
public import Nyll.EtaleFundamentalGroups.GeometricFiber.UniformArithmeticTrivialization

/-! # A finite quotient killing bounded Chow characters on a pencil -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve

namespace AlgebraicGeometry.PointedCurveFibration

open HigherDimensionalClassFieldTheory

local notation "T" => AddCircle (1 : ℚ)
local notation "M" => Multiplicative T

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} [IsProper p]
    (F : PointedCurveFibration p) (θ : ChowZero p →+ T)
    (hσ : ∀ (E : Type u) [Field E] [Finite E] (w : Spec (.of E) ⟶ F.W),
      θ (ChowZero.fieldPoint p ((w ≫ F.σ) ≫ F.i)) = 0)

open ProCGroups.ProC.OpenNormalSubgroup

include hσ in
/-- A bounded Chow character vanishing along the section vanishes on each
point whose Frobenius is trivial in a single finite quotient of the
fundamental group of the restricted total space. -/
theorem exists_section_quotient (n : ℕ) [NeZero n] (hn : ∀ b, n • θ b = 0) :
    ∃ (U : F.W.Opens) (hU : (U : Set F.W).Nonempty) (ha : IsAffineOpen U),
      let F' := F.restrict U hU ha
      let := F'.integral
      ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (b : Spec (.of Ω) ⟶ F'.Y),
        ∃ (Q : Type (u + 1)) (_ : Group Q) (_ : Finite Q) (_ : TopologicalSpace Q)
          (_ : DiscreteTopology Q) (δ : π₁ᵉᵗ(b) →ₜ* Q), Function.Surjective δ ∧
          ∀ (E : Type u) [Field E] [Finite E] (t : Spec (.of E) ⟶ F'.Y) (γ : π₁ᵉᵗ(b)),
            IsFieldFrobenius b t γ → δ γ = 1 →
              θ (ChowZero.fieldPoint p (t ≫ F'.i)) = 0 := by
  obtain ⟨U, hU, ha, V, hV, h⟩ := F.exists_trivializing_cover n
  let F' := F.restrict U hU ha
  have := F'.integral
  have := F'.connectedFibres
  obtain ⟨W, hW, _, hw⟩ := exists_uniform_arithmetic_trivializer.{u, 0} F'.π F'.σ n V h
  refine ⟨U, hU, ha, ?_⟩
  intro _ _ Ω _ _ b
  obtain ⟨v⟩ := nonempty_fiber_of_isConnected (fiber b) W
  let N := galoisPointStabilizer W b v
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, quotientProj N,
    quotientProj_surjective N, ?_⟩
  intro E _ _ t γ hγ hδ
  let _ : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  obtain ⟨Y, _, q, _, _, _, _, i, _, r, x, χ, a, hi, hr, hs, hx, hχ, hv, ha', he⟩ :=
    F'.exists_fibre_character θ (F.vanishes_on_restricted_section θ hσ U hU ha) t
  have hm (g) : χ g ^ n = 1 := by
    obtain ⟨y, hy⟩ := hv g
    exact Multiplicative.toAdd.injective
      ((toAdd_pow _ _).trans ((congrArg (n • ·) hy).trans (hn _)))
  rw [← hx] at hγ
  obtain ⟨u, hu⟩ := exists_fixed_of_fieldFrobenius_quotient_eq_one b W v i _ x γ hγ hδ a ha'
  have h1 := hw (t ≫ F'.π) q i hi r hr hs (AlgebraicClosure E) M χ hm hχ u a hu
  rw [← he, h1]
  rfl

end AlgebraicGeometry.PointedCurveFibration
