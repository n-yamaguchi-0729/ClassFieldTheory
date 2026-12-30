/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.RationalEquivalence

/-! # Unramified reciprocity on the Chow group over a finite field -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale Stacks.Chow

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (z : Spec (.of Ω) ⟶ X)

/-- Unramified reciprocity for a proper integral scheme of any dimension
over a finite field. The source is the ordinary Chow group of zero-cycles. -/
def reciprocity : ChowZero p →+ Additive (TopologicalAbelianization π₁ᵉᵗ(z)) :=
  let := QuasiCompact.compactSpace_of_compactSpace p
  ZeroCycle.descend (fieldChowSituation k) p (artin p z)
    (artin_principalDivisorPushforward p z)

/-- Compute reciprocity using any representative of the class. -/
@[simp]
theorem reciprocity_classOf (a : ZeroCycle X) :
    reciprocity p z (ChowZero.classOf p a) = artin p z a := by
  have := QuasiCompact.compactSpace_of_compactSpace p
  exact ZeroCycle.descend_toChow (fieldChowSituation k) (fun _ _ ↦ rfl) p (artin p z)
    (artin_principalDivisorPushforward p z) a

/-- Reciprocity takes a closed point to its arithmetic Frobenius class. -/
theorem reciprocity_point (x : closedPoints X) :
    let := p.finite_residueField_of_closed x
    reciprocity p z (ChowZero.classOf p (ZeroCycle.point x)) =
      Additive.ofMul (closedPointFrobenius z x) := by
  intro fin
  rw [reciprocity_classOf, artin_point]

/-- The closed-point prescription characterizes reciprocity uniquely. -/
theorem reciprocity_unique (f : ChowZero p →+ Additive (TopologicalAbelianization π₁ᵉᵗ(z)))
    (h : ∀ x : closedPoints X,
      let := p.finite_residueField_of_closed x
      f (ChowZero.classOf p (ZeroCycle.point x)) = Additive.ofMul (closedPointFrobenius z x)) :
    f = reciprocity p z :=
  ChowZero.hom_ext p fun x ↦ (h x).trans (reciprocity_point p z x).symm

/-- Existence and uniqueness with no choice of paths in the statement. -/
theorem existsUnique_reciprocity :
    ∃! f : ChowZero p →+ Additive (TopologicalAbelianization π₁ᵉᵗ(z)),
      ∀ x : closedPoints X,
      let := p.finite_residueField_of_closed x
      f (ChowZero.classOf p (ZeroCycle.point x)) = Additive.ofMul (closedPointFrobenius z x) :=
  ⟨reciprocity p z, reciprocity_point p z, reciprocity_unique p z⟩

end HigherDimensionalClassFieldTheory
