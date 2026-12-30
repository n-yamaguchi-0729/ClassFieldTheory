/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.ClassFieldTheory
public import Nyll.ClassFieldTheory.HigherDimensional.Curves.DegreeZero
public import Nyll.ClassFieldTheory.HigherDimensional.Curves.Density

/-! # Unramified class field theory of a smooth proper integral curve -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Curves

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (c : X ⟶ Spec (.of k))
    [IsCurve k c] [IsProper c] [SmoothOfRelativeDimension 1 c]
    {L : Type u} [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ X)

/-- The class field theorem for a smooth proper integral curve, without
requiring that the field of constants coincide with the base. -/
theorem isClassFieldTheory : IsClassFieldTheory c z :=
  ⟨finite_degreeZero c, reciprocity_injective c z, reciprocity_denseRange c z⟩

/-- Every element above an integral Frobenius power comes from a unique
class of the corresponding signed degree. -/
theorem existsUnique_of_degree (g : TopologicalAbelianization π₁ᵉᵗ(z)) (n : ℤ)
    (hg : abelianArithmetic k (AlgebraicClosure k) c z g =
      frobeniusPowers k (Multiplicative.ofAdd n)) :
    ∃! a : ChowZero c, ChowZero.degree c a = n ∧ (reciprocity c z a).toMul = g := by
  have := finite_degreeZero c
  obtain ⟨a, ha, he⟩ := (exists_reciprocity_iff c z (reciprocity_denseRange c z) g n).mpr hg
  exact ⟨a, ⟨ha, he⟩, fun b h ↦
    reciprocity_injective c z (Additive.toMul.injective (h.2.trans he.symm))⟩

end HigherDimensionalClassFieldTheory.Curves
