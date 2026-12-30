/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedBlowUpRationalSingularity

/-! # Projectivity of finite covers of projective schemes -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- A finite cover of a projective scheme over an affine base is projective
over the same base. The projective embedding supplies the ample line bundle
needed to exhibit the finite map as projective. -/
theorem IsProjectiveMorphism.precomp_of_isFinite {X Y S : Scheme.{u}} [IsAffine S]
    {p : X ⟶ S} (hp : IsProjectiveMorphism p) (f : Y ⟶ X) [IsFinite f] :
    IsProjectiveMorphism (f ≫ p) := by
  obtain ⟨M, hM, hm⟩ := Stacks.HProjective.exists_isAmple_of_isAffine S
  obtain ⟨L, hL, hl⟩ := exists_isAmple_of_isProjectiveMorphism p M hm hp
  exact (isProjectiveMorphism_of_isFinite f L hl).comp hp

end AlgebraicGeometry
