/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Projective
public import Nyll.SchemeTheory.Morphisms.ProjectiveConstants
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.FieldIndependence

/-! # Class field theory over the full field of constants -/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory

/-- The Kato–Saito theorem for smooth integral projective schemes over a
finite field. Passing to the field of global functions removes the need
for geometric integrality over the original field. -/
theorem isClassFieldTheory_integral
    {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    (hp : IsProjectiveMorphism p) (x : Spec (.of Ω) ⟶ X) :
    IsClassFieldTheory p x := by
  obtain ⟨K, _, _, _, q, _, _, hq, _⟩ := hp.exists_geometricallyIntegral_constants
  have : Finite K := Module.finite_of_finite k
  have := isProper_of_isProjectiveMorphism q hq
  exact (isClassFieldTheory q hq x).changeField p

end HigherDimensionalClassFieldTheory
