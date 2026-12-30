/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Basic
public import Nyll.ClassFieldTheory.HigherDimensional.ZeroCycles.Degree
public import Nyll.SchemeTheory.Cycles.Zero.ChowDegree

/-! # Functoriality and degree of the unramified reciprocity map -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (z : Spec (.of Ω) ⟶ X)

variable {L : Type u} [Field L] [IsSepClosed L]

/-- Changing the geometric base point transports the entire reciprocity map. -/
theorem reciprocity_basePoint (y : Spec (.of L) ⟶ X) (a : ChowZero p) :
    abelianBasePoint z y (reciprocity p z a).toMul = (reciprocity p y a).toMul := by
  obtain ⟨b, rfl⟩ := ChowZero.classOf_surjective p a
  rw [reciprocity_classOf, reciprocity_classOf, artin_basePoint]

/-- Reciprocity commutes with proper pushforward between integral schemes. -/
theorem reciprocity_push {Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ Spec (.of k))
    [IsProper q] (y : Spec (.of L) ⟶ Y) (f : X ⟶ Y) [IsProper f] (h : f ≫ q = p)
    (a : ChowZero p) :
    abelianFundamentalGroupHom z f y (reciprocity p z a).toMul =
      (reciprocity q y (ChowZero.push p q f h a)).toMul := by
  have := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨b, rfl⟩ := ChowZero.classOf_surjective p a
  rw [ChowZero.push_classOf, reciprocity_classOf, reciprocity_classOf, artin_push p z q y f]

/-- Arithmetic Frobenius raised to the signed degree computes the image
of a Chow class under the structural morphism. -/
theorem reciprocity_degree (κ : Type u) [Field κ] [Algebra k κ] [IsSepClosure k κ]
    [IsSepClosed κ] (a : ChowZero p) :
    let := Fintype.ofFinite k
    abelianArithmetic k κ p z (reciprocity p z a).toMul =
      FiniteField.frobeniusAlgEquivOfAlgebraic k κ ^ ChowZero.degree p a := by
  intro fin
  obtain ⟨b, rfl⟩ := ChowZero.classOf_surjective p a
  rw [reciprocity_classOf, ChowZero.degree_classOf, artin_degree]

end HigherDimensionalClassFieldTheory
