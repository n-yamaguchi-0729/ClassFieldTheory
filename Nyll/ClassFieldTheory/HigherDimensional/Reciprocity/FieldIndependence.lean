/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.ClassFieldTheory
public import Nyll.AlgebraicCurves.Models.ZeroCycles.DegreeFieldIndependence

/-! # Intrinsic unramified class field theory over finite fields -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k K Ω : Type u} [Field k] [Finite k] [Field K] [Finite K]
    [Field Ω] [IsSepClosed Ω] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [IsProper p] (q : X ⟶ Spec (.of K)) [IsProper q]
    (x : Spec (.of Ω) ⟶ X)

/-- On a fixed scheme over two finite fields, changing the structure map
does not change the closed point Frobenius elements. -/
theorem reciprocity_changeField (a : ChowZero p) :
    reciprocity q x (ChowZero.changeField p q a) = reciprocity p x a := by
  obtain ⟨b, rfl⟩ := ChowZero.classOf_surjective p a
  simp only [ChowZero.changeField_classOf, reciprocity_classOf, artin]

variable {p x}

/-- Class field theory is invariant under a change of finite field of
definition, with no compatibility required of the two structure maps. -/
theorem IsClassFieldTheory.changeField (hp : IsClassFieldTheory p x) :
    IsClassFieldTheory q x := by
  have := hp.finite
  refine ⟨ChowZero.finite_degree_ker_changeField p q, ?_, ?_⟩
  · intro a b h
    apply (ChowZero.changeFieldEquiv q p).injective
    apply hp.injective
    change reciprocity p x (ChowZero.changeField q p a) =
      reciprocity p x (ChowZero.changeField q p b)
    rwa [reciprocity_changeField, reciprocity_changeField]
  · refine Dense.mono ?_ hp.dense
    rintro _ ⟨a, rfl⟩
    exact ⟨Multiplicative.ofAdd (ChowZero.changeField p q a.toAdd),
      congrArg Additive.toMul (reciprocity_changeField p q x a.toAdd)⟩

end HigherDimensionalClassFieldTheory
