/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.REquivalence
public import Nyll.SchemeTheory.ProjectiveSpace.RTrivialProduct

/-! # Zero-cycles on projective spaces and their products -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry.ProjSpace

namespace AlgebraicGeometry.ChowZero

variable (k : Type u) [Field k] (n : ℕ)

/-- The degree of zero-cycles on any projective space over a field is
an isomorphism onto the integers, in all characteristics. -/
theorem degree_bijective_projectiveSpace : Function.Bijective (degree (π k n)) := by
  obtain ⟨s, hs, _⟩ := exists_section_all_charts k n
  have : IsProper (s ≫ π k n) := hs.symm ▸ inferInstanceAs (IsProper (𝟙 (Spec (.of k))))
  have : IsProper s := IsProper.of_comp s (π k n)
  apply degree_bijective_of_fieldPoint (π k n) s hs
  intro jac E _ x _
  refine REquivalent.classOf_eq (π k n)
    (hasRTrivialFibers_π k n E x ((x ≫ π k n) ≫ s) ?_)
  rw [Category.assoc, hs, Category.comp_id]

/-- Products with projective space preserve the full Chow group of
zero-cycles even on a singular proper base. -/
theorem push_bijective_projectiveSpace {Y : Scheme.{u}} (q : Y ⟶ Spec (.of k)) [IsProper q] :
    Function.Bijective (push (pullback.fst q (π k n) ≫ q) q (pullback.fst q (π k n)) rfl) := by
  obtain ⟨h, s, hs⟩ := projectiveSpaceProjection q n
  exact h.push_bijective _ q rfl s hs

end AlgebraicGeometry.ChowZero
