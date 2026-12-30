/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Rational.REquivalence
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Spectrum
public import Nyll.AlgebraicCurves.Models.ZeroCycles.ProjectiveSpace
public import Nyll.SchemeTheory.ProjectiveSpace.Smooth

/-! # Class field theory of projective spaces and products -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace

namespace HigherDimensionalClassFieldTheory

attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj

variable {k Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] {Y : Scheme.{u}} [IsIntegral Y]
    {q : Y ⟶ Spec (.of k)} [IsProper q] {w : Spec (.of L) ⟶ Y}

/-- Class field theory for projective spaces of arbitrary dimension
over a finite field. -/
theorem isClassFieldTheory_projectiveSpace (k : Type u) [Field k] [Finite k] (n : ℕ)
    (z : Spec (.of Ω) ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) :
    IsClassFieldTheory (π k n) z := by
  obtain ⟨s, hs, _⟩ := exists_section_all_charts k n
  have : Smooth (π k n) := smooth_π k n
  have := Smooth.isNormalIntegral_of_isIntegral (π k n)
  exact (isClassFieldTheory_spec (z ≫ π k n)).of_rTrivialFibers
    (π k n) (Category.comp_id _) (hasRTrivialFibers_π k n) s hs

/-- Class field theory is stable under product with a projective space
for smooth proper integral schemes over finite fields. -/
theorem IsClassFieldTheory.prod_projectiveSpace [Smooth q] (h : IsClassFieldTheory q w)
    (n : ℕ) (z : Spec (.of Ω) ⟶ Limits.pullback q (π k n)) :
    let _ : Smooth (π k n) := smooth_π k n
    let _ : GeometricallyIntegral (π k n) := projectiveSpace_geometricallyIntegral k n
    let _ := LocallyOfFiniteType.isLocallyNoetherian q
    IsClassFieldTheory (Limits.pullback.fst q (π k n) ≫ q) z := by
  intro sm gi noeth
  let f := Limits.pullback.fst q (π k n)
  have := Smooth.isNormalIntegral_of_isIntegral (f ≫ q)
  obtain ⟨hr, s, hs⟩ := projectiveSpaceProjection q n
  exact h.of_rTrivialFibers f rfl hr s hs

end HigherDimensionalClassFieldTheory
