/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Basic
public import Nyll.ClassFieldTheory.HigherDimensional.Curves.ArtinComparison

/-! # Injectivity on smooth proper curves -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Curves

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (c : X ⟶ Spec (.of k))
    [IsCurve k c] [IsProper c] [SmoothOfRelativeDimension 1 c]

local notation "F" => X.functionField
local notation "Ω" => SeparableClosure F
local notation "η" => X.genericExtensionMorphism Ω

/-- On a smooth proper curve the kernel of the cycle class map consists
precisely of principal divisors. -/
theorem classOf_eq_zero_iff (a : ZeroCycle X) :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    ChowZero.classOf c a = 0 ↔ Divisor.IsPrincipal (divisorEquiv c a) := by
  intro base
  refine ⟨fun h ↦ (artin_eq_zero_iff c η a).mp ?_, classOf_eq_zero_of_principal c a⟩
  rw [← reciprocity_classOf, h, map_zero]

/-- Reciprocity is injective on the Chow group of a smooth proper curve,
with any geometric base point. -/
theorem reciprocity_injective {L : Type u} [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ X) :
    Function.Injective (reciprocity c z) := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  apply (injective_iff_map_eq_zero (reciprocity c z)).mpr
  intro a
  obtain ⟨b, rfl⟩ := ChowZero.classOf_surjective c a
  rw [reciprocity_classOf]
  exact fun h ↦ (classOf_eq_zero_iff c b).mpr ((artin_eq_zero_iff c z b).mp h)

end HigherDimensionalClassFieldTheory.Curves
