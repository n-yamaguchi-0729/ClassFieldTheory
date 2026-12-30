/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.ChowDegree

/-! # Functoriality of zero-dimensional Chow groups -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ChowZero

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p]
    (q : Y ⟶ Spec (.of k)) [IsProper q] (r : Z ⟶ Spec (.of k)) [IsProper r]

/-- Pushing forward by the identity does not change a Chow class. -/
theorem push_id : push p p (𝟙 X) (Category.id_comp p) = AddMonoidHom.id _ := by
  have := LocallyOfFiniteType.jacobsonSpace p
  apply hom_ext
  intro x
  rw [push_classOf, ZeroCycle.push_id]
  rfl

/-- Functoriality for proper morphisms over a field, at the level of homomorphisms. -/
theorem push_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsProper f] [IsProper g]
    (hf : f ≫ q = p) (hg : g ≫ r = q) :
    push p r (f ≫ g) (by rw [Category.assoc, hg, hf]) =
      (push q r g hg).comp (push p q f hf) := by
  have := LocallyOfFiniteType.jacobsonSpace q
  have := LocallyOfFiniteType.jacobsonSpace r
  apply hom_ext
  intro x
  rw [AddMonoidHom.comp_apply, push_classOf, push_classOf, push_classOf, ZeroCycle.push_comp]
  rfl

/-- A section on schemes supplies a right inverse on Chow groups. -/
theorem push_rightInverse (f : X ⟶ Y) (s : Y ⟶ X) [IsProper f] [IsProper s]
    (hf : f ≫ q = p) (hs : s ≫ f = 𝟙 Y) :
    Function.RightInverse (push q p s (by rw [← hf, ← Category.assoc, hs, Category.id_comp]))
      (push p q f hf) := by
  intro a
  have h := push_comp q p q s f (by rw [← hf, ← Category.assoc, hs, Category.id_comp]) hf
  simp only [hs, push_id] at h
  exact DFunLike.congr_fun h.symm a

end AlgebraicGeometry.ChowZero
