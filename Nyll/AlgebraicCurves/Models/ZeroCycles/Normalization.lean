/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.Birational
public import Nyll.AlgebraicCurves.Models.Construction.SmoothNormalization

/-! # Reducing principal zero-cycles to smooth proper curves -/

public section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.ZeroCycle

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsCurve k p] [IsProper p]

/-- Over a perfect field, every principal zero-cycle on a proper integral curve
comes from a principal zero-cycle on a smooth proper curve by a finite map.
The map is the actual normalization and the lifted function is nonzero. -/
theorem exists_smooth_curve_principal {f : X.functionField} (hf : f ≠ 0) :
    let := LocallyOfFiniteType.jacobsonSpace p
    ∃ (Y : Scheme.{u}) (ν : Y ⟶ X) (_ : IsFinite ν) (_ : IsCurve k (ν ≫ p))
      (_ : IsProper (ν ≫ p)) (_ : SmoothOfRelativeDimension 1 (ν ≫ p))
      (g : Y.functionField), g ≠ 0 ∧ push ν (principal (ν ≫ p) g) = principal p f := by
  intro jac
  let Y := normalizationSchemeOverField k p
  let ν : Y ⟶ X := normalizationOverField k p
  obtain ⟨fin, dom, hbir, hY, hproper, hsmooth⟩ := smooth_normalization_of_isCurve p
  exact ⟨Y, ν, fin, hY, hproper, hsmooth,
    dominantFunctionFieldMap ν f, (map_ne_zero_iff _ (RingHom.injective _)).mpr hf,
    push_principal_of_birational p (ν ≫ p) ν rfl hbir f hf⟩

end AlgebraicGeometry.ZeroCycle
