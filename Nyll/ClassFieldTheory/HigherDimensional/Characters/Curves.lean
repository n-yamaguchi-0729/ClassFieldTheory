/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Characters.Functoriality
public import Nyll.ClassFieldTheory.HigherDimensional.Characters.Frobenius
public import Nyll.ClassFieldTheory.HigherDimensional.Characters.OpenInterpolation
public import Nyll.ClassFieldTheory.HigherDimensional.Curves.ClassFieldTheory

/-! # Unramified characters on test curves -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory

attribute [local instance] IsVariety.toIsIntegral

variable {k L Ω : Type u} [Field k] [Field L] [Finite L]
    [Field Ω] [IsSepClosed Ω] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p]
    (c : Y ⟶ Spec (.of L)) [IsCurve L c] [IsProper c] [SmoothOfRelativeDimension 1 c]
    (z : Spec (.of Ω) ⟶ Y) (f : Y ⟶ X) [IsProper f]

local notation "T" => AddCircle (1 : ℚ)
local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)

/-- Every rational-circle character on a proper scheme gives a unique
unramified character on each smooth proper curve mapping to the scheme.
The two structure morphisms may have different ground fields. -/
theorem existsUnique_character_on_curve (χ : ChowZero p →+ T) :
    let := LocallyOfFiniteType.jacobsonSpace p
    ∃! ψ : Additive G →+ T,
      @Continuous (Additive G) T _ ⊥ ψ ∧ ∀ x : closedPoints Y,
        let := c.finite_residueField_of_closed x
        ψ (Additive.ofMul (closedPointFrobenius z x)) =
          f.residueDegree x.val •
            χ (ChowZero.classOf p (ZeroCycle.point (f.onClosedPoints x))) := by
  intro jac
  have h := Curves.isClassFieldTheory c z
  let φ := χ.comp (ChowZero.intrinsicPush c p f)
  refine ⟨h.character φ, ⟨h.continuous_character φ,
    h.character_intrinsicPush_frobenius p f χ⟩, ?_⟩
  rintro ψ ⟨hc, he⟩
  apply h.character_ext φ hc
  intro x fin
  rw [he x, AddMonoidHom.comp_apply, ChowZero.intrinsicPush_classOf, ZeroCycle.push_point,
    map_nsmul, map_nsmul]

include c in
/-- A smooth proper test curve interpolates the values at all finite-field-valued
points, also after extending their residue fields. The curve and target need not
have the same field of definition. -/
theorem interpolatesOn_curve (χ : ChowZero p →+ T) : InterpolatesOn χ f := by
  intro A _ _ w
  let h := Curves.isClassFieldTheory c w
  let θ := χ.comp (ChowZero.intrinsicPush c p f)
  refine ⟨h.piCharacter θ, h.continuous_piCharacter θ, ?_⟩
  intro E _ _ x g hg
  rw [h.piCharacter_frobenius θ hg]
  exact congrArg χ (ChowZero.intrinsicPush_fieldPoint c p f x)

include c in
/-- On each individual curve the primary exponent is uniformly bounded
over all closed points. No boundedness on the ambient scheme is assumed. -/
theorem exists_primary_exponent_on_curve {ℓ : ℕ} (hℓ : ℓ.Prime)
    {χ : ChowZero p →+ T} (hχ : IsPrimaryCharacter ℓ χ) :
    let := LocallyOfFiniteType.jacobsonSpace p
    ∃ n : ℕ, ∀ x : closedPoints Y,
      ℓ ^ n • (f.residueDegree x.val •
        χ (ChowZero.classOf p (ZeroCycle.point (f.onClosedPoints x)))) = 0 := by
  intro jac
  let φ := χ.comp (ChowZero.intrinsicPush c p f)
  have hφ : IsPrimaryCharacter ℓ φ := fun a ↦ hχ (ChowZero.intrinsicPush c p f a)
  have := Curves.finite_degreeZero c
  have : Finite (Set.range φ) := finite_range_of_finite_degree_ker (ChowZero.degree c) φ
  obtain ⟨n, hn⟩ := (hφ.finite_range_iff hℓ).mp (Set.toFinite (Set.range φ))
  refine ⟨n, fun x ↦ ?_⟩
  have he := hn (ChowZero.classOf c (ZeroCycle.point x))
  unfold φ at he
  rw [AddMonoidHom.comp_apply,
    ChowZero.intrinsicPush_classOf, ZeroCycle.push_point, map_nsmul, map_nsmul] at he
  exact he

end HigherDimensionalClassFieldTheory
