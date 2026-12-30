/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Curves.ArtinComparison
public import Nyll.AlgebraicCurves.Models.ZeroCycles.Normalization

/-! # The reciprocity law on all proper integral curves -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve

namespace HigherDimensionalClassFieldTheory.Curves

attribute [local instance] IsVariety.toIsIntegral

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of k)) [IsCurve k c] [IsProper c]
    (z : Spec (.of Ω) ⟶ X)

/-- Vanishing on principal divisors on a smooth curve follows from the
identification of closed-point Frobenius with the unramified Artin image. -/
theorem artin_principal_of_smooth [SmoothOfRelativeDimension 1 c]
    {f : X.functionField} (hf : f ≠ 0) :
    artin c z (ZeroCycle.principal c f) = 0 := by
  let _ : Algebra k X.functionField := (baseToFunctionField c).toAlgebra
  exact (artin_eq_zero_iff c z _).mpr ⟨f, hf, divisorEquiv_principal c hf⟩

/-- The reciprocity law on any proper integral curve, including its singular points. -/
theorem artin_principal {f : X.functionField} (hf : f ≠ 0) :
    artin c z (ZeroCycle.principal c f) = 0 := by
  have := LocallyOfFiniteType.jacobsonSpace c
  obtain ⟨Y, ν, hν, hY, hp, hs, g, hg, he⟩ := ZeroCycle.exists_smooth_curve_principal c hf
  let y := Y.genericExtensionMorphism (SeparableClosure Y.functionField)
  apply Additive.toMul.injective
  rw [← he, ← artin_push (ν ≫ c) y c z ν, artin_principal_of_smooth _ _ hg, toMul_zero,
    map_one, toMul_zero]

end HigherDimensionalClassFieldTheory.Curves
