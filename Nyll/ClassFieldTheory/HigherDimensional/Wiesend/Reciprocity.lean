/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricClassGroup
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.PointDensity

/-! # Reciprocity for the Wiesend group over a finite field

The maps on the open normalizations descend from unrestricted Artin
reciprocity. The gluing condition is the Frobenius pushforward formula.
Neither the ambient scheme nor its closed curves need be smooth or proper.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k L : Type u} [Field k] [Finite k] [Field L] [IsSepClosed L]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (z : Spec (.of L) ⟶ X)

local notation "B" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))

/-- Each closed curve contributes a continuous homomorphism. The local
calculation at each point is made before pushing to the ambient scheme. -/
theorem exists_curve_map (C : ClosedCurve p) :
    ∃ g : CurveClasses C.base →+ B, Continuous g ∧
      ∀ x, g (curvePoint C.base x) = artin p z (centre p C x) := by
  let η := C.normalized.genericExtensionMorphism (SeparableClosure C.normalized.functionField)
  obtain ⟨ψ, hc, _, _, he⟩ := exists_curveArtin C.base η
  let θ := abelianFundamentalGroupHom η C.inclusion z
  refine ⟨θ.toMonoidHom.toAdditive.comp ψ, θ.continuous.comp hc, ?_⟩
  intro x
  have := LocallyOfFiniteType.jacobsonSpace p
  have h : ψ (curvePoint C.base x) = artin C.base η (ZeroCycle.point x) :=
    (he x).trans (artin_point C.base η x).symm
  rw [AddMonoidHom.comp_apply, h]
  exact congrArg Additive.ofMul (artin_push C.base η p z C.inclusion (ZeroCycle.point x))

/-- Existence of a continuous extension of the unramified Artin map to
all local boundary terms, with arbitrary wild ramification. -/
theorem exists_reciprocity :
    ∃ ρ : Classes p →+ B, Continuous ρ ∧ ∀ d, ρ (cycles p d) = artin p z d := by
  choose g hc he using exists_curve_map p z
  obtain ⟨ρ, ⟨hρ, hd, _⟩, _⟩ := existsUnique_lift p (artin p z) g hc he
  exact ⟨ρ, hρ, hd⟩

/-- Geometric reciprocity on the class group, based at the specified
geometric point. -/
def reciprocity : Classes p →+ B := (exists_reciprocity p z).choose

theorem continuous_reciprocity : Continuous (reciprocity p z) :=
  (exists_reciprocity p z).choose_spec.1

@[simp]
theorem reciprocity_cycles (d : ZeroCycle X) : reciprocity p z (cycles p d) = artin p z d :=
  (exists_reciprocity p z).choose_spec.2 d

/-- Closed points have their original Frobenius, with no adjustment
by the full field of constants of the ambient scheme. -/
theorem reciprocity_point (x : closedPoints X) :
    let := p.finite_residueField_of_closed x
    reciprocity p z (cycles p (ZeroCycle.point x)) =
      Additive.ofMul (closedPointFrobenius z x) :=
  (reciprocity_cycles p z _).trans (artin_point p z x)

theorem reciprocity_dense_of_fieldFrobenius [IsSeparated p]
    (hd : Dense (fieldFrobeniusElements z)) : DenseRange (reciprocity p z) := by
  refine Dense.mono ?_ (artin_dense_of_fieldFrobenius p z hd)
  rintro _ ⟨a, rfl⟩
  exact ⟨cycles p a, reciprocity_cycles p z a⟩

end HigherDimensionalClassFieldTheory.Wiesend
