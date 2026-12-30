/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveClasses
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.PointDensity
public import Nyll.GaloisCohomology.ProfiniteIntegers.IntegralDensity
import Nyll.EtaleFundamentalGroups.Frobenius.OpenCurve
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Approximation by closed points on an open curve

Chebotarev gives approximation of the profinite Artin value. Reflecting
density through the compact degree-zero part makes the approximation
valid in the finer idèle class topology as well.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open TopologicalSpace ProCGroups.Abelian EtaleFundamentalGroups.Inertia FunctionField.RayClass
open ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k L : Type u} [Field k] [Finite k] [Field L] [IsSepClosed L]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

local notation "F" => X.functionField
local notation "v" => closedPointPlace c

/-- Send divisors on the open curve to their classes, with no terms
at infinity. -/
def curveCycles : ZeroCycle X →+ CurveClasses c := ZeroCycle.lift (curvePoint c)

omit [Finite k] in
@[simp]
theorem curveCycles_point (x : closedPoints X) :
    curveCycles c (ZeroCycle.point x) = curvePoint c x := ZeroCycle.lift_point _ x

/-- Compactness of the degree-zero group for the original base field. -/
theorem isCompact_curveDegree_ker :
    IsCompact ((curveDegree c).ker : Set (CurveClasses c)) := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  have := essFiniteType_functionField c
  obtain ⟨a, t, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  change IsCompact ((openCurveBaseDegree v).toMonoidHom.ker : Set (OpenCurveClasses v))
  have he : (openCurveBaseDegree v).toMonoidHom.ker = (openCurveDegree v).ker := by
    ext x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (interiorUnitClasses v) x
    exact (FunctionField.IdeleClassGroup.normalizedDegree_eq_one_iff b).symm
  rw [he]
  exact isCompact_openCurveDegree_ker v

variable (z : Spec (.of L) ⟶ X)

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)

theorem curveArtin_cycles (ψ : CurveClasses c →+ Additive Π)
    (he : ∀ x : closedPoints X, let := c.finite_residueField_of_closed x;
      ψ (curvePoint c x) = Additive.ofMul (closedPointFrobenius z x)) :
    ψ.comp (curveCycles c) = artin c z := by
  apply ZeroCycle.hom_ext
  intro x
  rw [AddMonoidHom.comp_apply, curveCycles_point, he, artin_point]

include z in
/-- Approximation in the idèle class group, where the degree must be
matched as an integer. -/
private theorem curveCycles_dense_at : DenseRange (curveCycles c) := by
  let _ : Algebra k F := (baseToFunctionField c).toAlgebra
  let _ := curveFunctionField c
  have := essFiniteType_functionField c
  obtain ⟨a, t, ff⟩ := ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one k F)
  have : TotallyDisconnectedSpace Π :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  obtain ⟨ρ, D, hρ, hD, hi, _⟩ := openCurveReciprocity_exact c z
  have hδ (x : OpenCurveClasses v) :
      (D (ρ x)).toAdd = ((openCurveDegree v x).toAdd : ZHat) := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (interiorUnitClasses v) x
    change (D (ρ (toOpenCurveClasses v b))).toAdd = _
    rw [hρ, hD, FunctionField.absoluteAbelianDegree_artin]
    rfl
  apply denseRange_of_dense_reciprocity (openCurveDegree v) ρ D hδ hi
    (isCompact_openCurveDegree_ker v) (curveCycles c)
  let ψ : CurveClasses c →+ Additive Π := ρ.toMonoidHom.toAdditive
  have he (x : closedPoints X) :
      let := c.finite_residueField_of_closed x
      ψ (curvePoint c x) = Additive.ofMul (closedPointFrobenius z x) := by
    intro finX
    nyll_kernel_exact congrArg Additive.ofMul (openCurveReciprocity_point c z x ρ hρ)
  change DenseRange (ψ.comp (curveCycles c))
  rw [curveArtin_cycles c z ψ he]
  exact artin_dense_of_fieldFrobenius c z (dense_fieldFrobeniusElements_curve c z)

theorem curveCycles_dense : DenseRange (curveCycles c) :=
  curveCycles_dense_at c (X.genericExtensionMorphism (SeparableClosure F))

end HigherDimensionalClassFieldTheory.Wiesend
