/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameFibreComparison
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClassicalTame
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameCurve
public meta import Nyll.SchemeTheory.Compat.KernelExact

/-! # The comparison square for tame reciprocity on a smooth open curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve LocalClassFieldTheory ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] [Finite k] {X C : Scheme.{u}} [IsIntegral X] [IsIntegral C]
    (d : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : X ⟶ C) [IsOpenImmersion j] [IsCurve k (j ≫ d)]

local notation "F" => X.functionField
local notation "η" => X.genericExtensionMorphism (SeparableClosure F)
local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(η)
local notation "τ" => TopologicalAbelianization.map (tameProjection d j η)
local notation "m" => openSourceBoundaryModulus d j

/-- Use the geometric compactification in the classical presentation. -/
def boundaryRayEquiv :
    let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
    let _ := curveFunctionField (j ≫ d)
    let _ := FunctionField.IdeleClassGroup.commGroup k F
    RayClassGroup m ≃* Multiplicative (TameClasses (j ≫ d)) := by
  intro base cv comm
  exact (QuotientGroup.quotientMulEquivOfEq
    (congrArg rayClassSubgroup (reducedBoundary_eq d j).symm)).trans
      (tameRayClassEquiv (j ≫ d))

@[simp]
theorem boundaryRayEquiv_mk :
    let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
    let _ := curveFunctionField (j ≫ d)
    let _ := FunctionField.IdeleClassGroup.commGroup k F
    ∀ a : FunctionField.IdeleClassGroup k F, (boundaryRayEquiv d j (QuotientGroup.mk a)).toAdd =
      tameQuotient (j ≫ d) (fromIdeleClass (j ≫ d) a).toAdd := by
  intro base cv comm a
  rfl

variable [IsNormalIntegral X]

omit [IsCurve k (j ≫ d)] in
private theorem absolute_ray_comparison :
    let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
      [HasPrincipalDivisors k F] (g : localAbsoluteAbelianProfinite F),
      tameRayEquiv d j (τ (genericAbelianProjection η g)) =
        QuotientGroup.mk' (artinRaySubgroup m) g := by
  intro base alg tower ff pr g
  obtain ⟨σ, rfl⟩ := TopologicalAbelianization.surjective_mk _ g
  erw [genericAbelianProjection_mk, TopologicalAbelianization.map_apply_mk]
  exact tameRayHom_fieldSource d j σ

/-- Transport along the two equivalences identifies the two Artin maps
on every ray class, with their original tame fundamental group targets. -/
theorem tameFibreEquiv_reciprocity :
    let _ : Algebra k F := (baseToFunctionField (j ≫ d)).toAlgebra
    let _ := curveFunctionField (j ≫ d)
    let _ := FunctionField.IdeleClassGroup.commGroup k F
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
      (a : RayClassGroup m),
      tameFibreEquiv d j (tameReciprocity (j ≫ d) η (boundaryRayEquiv d j a).toAdd).toMul =
        tameCurveReciprocity d j a := by
  intro base cv comm alg tower ff a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (rayClassSubgroup m) a
  change tameFibreEquiv d j (tameReciprocity (j ≫ d) η
    (boundaryRayEquiv d j (QuotientGroup.mk b)).toAdd).toMul =
      (tameRayEquiv d j).symm (rayClassAbsoluteArtin m _)
  rw [boundaryRayEquiv_mk, tameReciprocity_mk, reciprocity_fromIdeleClass,
    rayClassAbsoluteArtin_mk]
  change tameFibreEquiv d j (toTame (j ≫ d) η _) = _
  rw [tameFibreEquiv_toTame, ContinuousMulEquiv.eq_symm_apply]
  nyll_kernel_exact absolute_ray_comparison d j (FunctionField.absoluteArtin k F b)

end HigherDimensionalClassFieldTheory.Wiesend
