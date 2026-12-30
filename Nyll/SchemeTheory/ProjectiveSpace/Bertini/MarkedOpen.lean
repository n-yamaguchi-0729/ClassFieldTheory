/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.MarkedCurve
public import Nyll.SchemeTheory.Morphisms.ClosedPointResidue

/-! # Marked curves on opens in smooth projective varieties -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [Finite k] {P U : Scheme.{u}} [IsIntegral P] [Nonempty U]
    (p : P ⟶ Spec (.of k)) [Smooth p] (hp : IsProjectiveMorphism p) (hd : 0 < topologicalKrullDim P)
    (j : U ⟶ P) [IsOpenImmersion j]

include hp hd in
/-- A further point in the given open ensures that the projective curve
constructed by Bertini meets it, even when the marked set is empty. -/
theorem exists_finite_smooth_curve_on_open {S : Set U} (hS : S.Finite) (m : ℕ) (hm : 0 < m) :
    ∃ (n : ℕ) (C : Scheme.{u}) (i : C ⟶ U), 0 < n ∧ Nat.Coprime n m ∧
      IsIntegral C ∧ IsFinite i ∧ SmoothOfRelativeDimension 1 (i ≫ j ≫ p) ∧
      i.LiftsFiniteFieldPoints S n := by
  have := LocallyOfFiniteType.jacobsonSpace (j ≫ p)
  obtain ⟨u, _, hu⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := U))
    isClosed_univ.isLocallyClosed
  have : Finite (U.residueField u) := (j ≫ p).finite_residueField_of_closed ⟨u, hu⟩
  let x : Spec (.of (U.residueField u)) ⟶ U := U.fromSpecResidueField u
  obtain ⟨n, C, i, hn, hcop, hC, -, hi, hsm, hl⟩ :=
    exists_finite_smooth_curve_lifting p hp hd
      ((hS.union (Set.finite_range x)).image j) m hm
  obtain ⟨ho, hfin, htest⟩ := hl.restrict j
  have he : S ∪ Set.range x ⊆ j ⁻¹' (j '' (S ∪ Set.range x)) := Set.subset_preimage_image _ _
  obtain ⟨E, _, _, _, y, _, _⟩ := htest x (Set.subset_union_right.trans he)
  have : Nonempty ↑(pullback i j) := ⟨y default⟩
  refine ⟨n, _, pullback.snd i j, hn, hcop, isIntegral_of_isOpenImmersion (pullback.fst i j),
    hfin, ?_, fun t ht ↦ htest t (ht.trans (Set.subset_union_left.trans he))⟩
  rw [← Category.assoc, ← pullback.condition, Category.assoc]
  exact smoothOfRelativeDimension_comp 0 1 (pullback.fst i j) (i ≫ p)

end AlgebraicGeometry
