/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Density.Projective
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Completion
public import Nyll.ClassFieldTheory.HigherDimensional.Reduction.Surface
public import Nyll.ClassFieldTheory.HigherDimensional.Surfaces.Injectivity

/-! # Unramified class field theory for smooth projective varieties over finite fields -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory

/-- The Kato–Saito theorem for a smooth projective geometrically integral variety
over a finite field. Reciprocity is injective with dense image, and degree zero is
finite. The resulting `IsClassFieldTheory.equiv` identifies the Chow group with
the integral-degree fibre product. Its profinite completion is identified with
the full abelianized fundamental group by `IsClassFieldTheory.completionEquiv`. -/
theorem isClassFieldTheory
    {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    [GeometricallyIntegral p] (hp : IsProjectiveMorphism p) (z : Spec (.of Ω) ⟶ X) :
    IsClassFieldTheory p z := by
  obtain ⟨_ | _ | d, hd⟩ := exists_nat_topologicalKrullDim p
  · rw [Nat.cast_zero] at hd
    exact isClassFieldTheory_of_dim_zero p z hd.le
  · rw [Nat.cast_one] at hd
    exact isClassFieldTheory_of_dim_one p z hd
  have hdim : 2 ≤ topologicalKrullDim X := by
    rw [hd]
    exact_mod_cast Nat.le_add_left 2 d
  have := geometricallyConnected_of_geometricallyIrreducible p
  apply (hasReciprocityImage p hp z).of_injective
  apply (injective_iff_map_eq_zero (reciprocity p z)).mpr
  intro a ha
  obtain ⟨K, _, _, _, _, Y, _, q, _, _, _, i, _, _, hq, hY, A, _, _, y, b, hb, he⟩ :=
    exists_kernel_push_surface p hp z hdim a ha 1 Nat.one_pos
  have hb' : b = 0 := injective_reciprocity_of_dim_two q hq y hY (hb.trans (map_zero _).symm)
  rw [← he, hb', map_zero]

end HigherDimensionalClassFieldTheory
