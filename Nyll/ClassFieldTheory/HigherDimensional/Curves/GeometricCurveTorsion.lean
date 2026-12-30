/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Curves.GeometricTorsion
public import Nyll.EtaleFundamentalGroups.Cohomology.CurveCharacters
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral
public import Nyll.SchemeTheory.Morphisms.SmoothCurve
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Torsion-freeness for geometric curves over finite fields -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open EtaleFundamentalGroups.Cohomology

namespace HigherDimensionalClassFieldTheory.Curves

/-- The geometric abelianization of a proper smooth geometrically connected
curve over a finite field is torsion-free. This includes torsion of order
divisible by the characteristic. -/
theorem geometric_curve_eq_one_of_pow_eq_one
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] [SmoothOfRelativeDimension 1 p]
    [GeometricallyConnected p] (L : Type u) [Field L] [Algebra k L] [IsSepClosure k L]
    [IsAlgClosed L] (z : GeometricPoint (Limits.pullback (ξ k L) p)) (n : ℕ) [NeZero n] :
    ∀ a : TopologicalAbelianization π₁ᵉᵗ(z.hom), a ^ n = 1 → a = 1 := by
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have : GeometricallyIntegral p := Smooth.geometricallyIntegral_of_geometricallyConnected p
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton p
  have : IsCurve k p := SmoothOfRelativeDimension.isCurve p
  let q := Limits.pullback.fst (ξ k L) p
  have : IsIntegral (Limits.pullback (ξ k L) p) :=
    GeometricallyIntegral.isIntegral_of_subsingleton q
  have : IsCurve L q := SmoothOfRelativeDimension.isCurve q
  have hd := (IsCurve.topologicalKrullDim_eq_one q).le
  let F := AlgebraicClosure ℚ
  let : TopologicalSpace (_root_.rootsOfUnity n F) := ⊥
  let : DiscreteTopology (_root_.rootsOfUnity n F) := ⟨rfl⟩
  have : Finite (π₁ᵉᵗ(z.hom) →ₜ* _root_.rootsOfUnity n F) :=
    finite_characters_of_isProper_curve q hd z (_root_.rootsOfUnity n F)
  intro a ha
  exact geometric_abelianization_pow_injective_of_finite_characters p L z.hom n F
    (ha.trans (one_pow _).symm)

end HigherDimensionalClassFieldTheory.Curves
