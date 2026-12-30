/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Curves.MarkedCharacter
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PointedCurveRestriction
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PointedFieldFibre

/-! # Arithmetic characters on individual members of a pencil -/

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

include hσ in
/-- Vanishing on the section is preserved by restricting the parameter space. -/
theorem vanishes_on_restricted_section (U : F.W.Opens) (hU : (U : Set F.W).Nonempty)
    (ha : IsAffineOpen U) :
    let F' := F.restrict U hU ha
    ∀ (E : Type u) [Field E] [Finite E] (w : Spec (.of E) ⟶ F'.W),
      θ (ChowZero.fieldPoint p ((w ≫ F'.σ) ≫ F'.i)) = 0 := by
  intro F' E _ _ w
  rw [Category.assoc, F.restrict_section U hU ha]
  change Spec (.of E) ⟶ U.toScheme at w
  change θ (ChowZero.fieldPoint p (w ≫ U.ι ≫ F.σ ≫ F.i)) = 0
  simpa only [Category.assoc] using hσ E (w ≫ U.ι)

include hσ in
/-- Lift a point to its smooth proper arithmetic fibre and evaluate the
given Chow character on that fibre by class field theory. The resulting
character is trivial on the marked section. -/
theorem exists_fibre_character
    {E : Type u} [Field E] [Finite E] (t : Spec (.of E) ⟶ F.Y) :
    let _ : TopologicalSpace T := ⊥
    let z := ξ E (AlgebraicClosure E)
    let w := t ≫ F.π
    ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (q : Y ⟶ Spec (.of E))
      (_ : IsProper q) (_ : IsCurve E q) (_ : SmoothOfRelativeDimension 1 q)
      (_ : GeometricallyConnected q) (i : Y ⟶ F.Y) (_ : IsProper (i ≫ F.i))
      (r x : Spec (.of E) ⟶ Y) (χ : π₁ᵉᵗ(z ≫ r) →ₜ* M) (a : π₁ᵉᵗ(z ≫ r)),
      IsPullback i q F.π w ∧ r ≫ q = 𝟙 _ ∧ r ≫ i = w ≫ F.σ ∧ x ≫ i = t ∧
      χ.comp (fundamentalGroupHom r z) = 1 ∧
      (∀ g, ∃ b, (χ g).toAdd = θ (ChowZero.intrinsicPush q p (i ≫ F.i) b)) ∧
      IsFieldFrobenius (z ≫ r) x a ∧ (χ a).toAdd = θ (ChowZero.fieldPoint p (t ≫ F.i)) := by
  intro τ z w
  obtain ⟨Y, _, q, _, _, _, _, i, _, r, x, hi, hq, hr, hx⟩ :=
    F.exists_marked_field_fibre t
  let j := i ≫ F.i
  have : IsProper j := inferInstanceAs (IsProper (i ≫ F.i))
  have hr' : θ (ChowZero.fieldPoint p (r ≫ j)) = 0 := by
    change θ (ChowZero.fieldPoint p (r ≫ i ≫ F.i)) = 0
    rw [← Category.assoc, hr]
    exact hσ E w
  obtain ⟨χ, hχ, hv, he⟩ :=
    Curves.exists_marked_character p q j r θ hr' (AlgebraicClosure E)
  obtain ⟨a, ha⟩ := exists_fieldFrobenius (z ≫ r) x
  refine ⟨Y, inferInstance, q, inferInstance, inferInstance, inferInstance,
    inferInstance, i, ‹IsProper j›, r, x, χ, a, hi, hq, hr, hx, hχ, hv, ha, ?_⟩
  rw [he x a ha]
  change θ (ChowZero.fieldPoint p (x ≫ i ≫ F.i)) = _
  rw [← Category.assoc, hx]

end AlgebraicGeometry.PointedCurveFibration
