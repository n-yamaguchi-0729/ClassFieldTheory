/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.RTrivial
public import Nyll.SchemeTheory.ProjectiveSpace.REquivalenceBaseChange

/-! # Projection from a product with projective space -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.ProjSpace

variable {k : Type u} [Field k] {Y : Scheme.{u}} (q : Y ⟶ Spec (.of k)) (n : ℕ)

/-- The first projection of the product with projective space admits
a section and has R-trivial fibres over arbitrary fields. -/
theorem projectiveSpaceProjection :
    HasRTrivialFibers (pullback.fst q (π k n)) ∧
    ∃ s : Y ⟶ pullback q (π k n), s ≫ pullback.fst q (π k n) = 𝟙 _ := by
  obtain ⟨t, ht, _⟩ := exists_section_all_charts k n
  refine ⟨(hasRTrivialFibers_π k n).baseChange (.of_hasPullback q (π k n)),
    pullback.lift (𝟙 _) (q ≫ t) ?_, pullback.lift_fst _ _ _⟩
  rw [Category.id_comp, Category.assoc, ht, Category.comp_id]

end AlgebraicGeometry.ProjSpace
