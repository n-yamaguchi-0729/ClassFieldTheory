/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurve
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianConstants
import Nyll.SchemeTheory.Descent.SmoothTwist
import Nyll.AlgebraicCurves.Models.FunctionFields.OpenPairFunctionField

/-! # Independence of the chosen finite field of constants

Restricting the ground field along a finite field inclusion does not
change the underlying closed points or their valuation rings. The curve
classes and their henselian subgroups therefore correspond. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicCurve
open EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable (k : Type u) [Field k] [Finite k] {C : Type u} [Field C] [Finite C] [Algebra k C]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of C)) [IsCurve C c] [SmoothOfRelativeDimension 1 c]

local notation "d" => c ≫ Spec.algebraMap k C
local notation "F" => X.functionField

omit [Finite k] [SmoothOfRelativeDimension 1 c] in
/-- Restriction of constants preserves dimension and integrality. -/
theorem isCurve_restrictConstants : IsCurve k d := by
  have := SemilinearDescent.finite_constants k C
  exact { toIsIntegral := inferInstance
          topologicalKrullDim_eq_one := IsCurve.topologicalKrullDim_eq_one (f := c) }

omit [IsCurve C c] in
/-- Finite extensions of finite fields are étale. -/
theorem smooth_restrictConstants : SmoothOfRelativeDimension 1 d := by
  have := SemilinearDescent.etale_constants k C
  exact smoothOfRelativeDimension_comp 1 0 c _

attribute [local instance] isCurve_restrictConstants smooth_restrictConstants

omit [Finite k] [Finite C] [SmoothOfRelativeDimension 1 c] in
theorem curveConstantsTower :
    let _ : Algebra k F := (baseToFunctionField d).toAlgebra
    let _ : Algebra C F := (baseToFunctionField c).toAlgebra
    IsScalarTower k C F := by
  intro base ext
  exact IsScalarTower.of_algebraMap_eq (baseToFunctionField_comp_algebraMap c)

theorem closedPointPlace_restrictConstants (x : closedPoints X) :
    let _ : Algebra k F := (baseToFunctionField d).toAlgebra
    let _ : Algebra C F := (baseToFunctionField c).toAlgebra
    let _ := curveConstantsTower k c
    (closedPointPlace c x).forgetConstants (K := k) = closedPointPlace d x := by
  intro base ext tower
  apply Place.ext
  apply ValuationSubring.toSubring_injective
  exact (closedPointPlace_range c x).symm.trans (closedPointPlace_range d x)

/-- Changing constants identifies the completed class groups. -/
def curveConstantEquiv : CurveClasses d ≃ₜ+ CurveClasses c := by
  let _ : Algebra k F := (baseToFunctionField d).toAlgebra
  let _ : Algebra C F := (baseToFunctionField c).toAlgebra
  have := curveConstantsTower k c
  have := curveFunctionField d
  have := curveFunctionField c
  have : Module.Finite k C := Module.Finite.of_finite
  let e := openCurveConstantEquiv (closedPointPlace d) (closedPointPlace c)
    (closedPointPlace_restrictConstants k c)
  let e' := MulEquiv.toAdditive e.toMulEquiv
  exact ⟨e', e.continuous, e.symm.continuous⟩

theorem curveConstantEquiv_mem_henselian_iff (a : CurveClasses d) :
    curveConstantEquiv k c a ∈ henselianCurveClasses c ↔ a ∈ henselianCurveClasses d := by
  let _ : Algebra k F := (baseToFunctionField d).toAlgebra
  let _ : Algebra C F := (baseToFunctionField c).toAlgebra
  have := curveConstantsTower k c
  have := curveFunctionField d
  have := curveFunctionField c
  have : Module.Finite k C := Module.Finite.of_finite
  exact openCurveConstantEquiv_mem_henselian_iff (closedPointPlace d) (closedPointPlace c)
    (closedPointPlace_restrictConstants k c) a.toMul

theorem curveConstantEquiv_point (x : closedPoints X) :
    curveConstantEquiv k c (curvePoint d x) = curvePoint c x := by
  let _ : Algebra k F := (baseToFunctionField d).toAlgebra
  let _ : Algebra C F := (baseToFunctionField c).toAlgebra
  have := curveConstantsTower k c
  have := curveFunctionField d
  have := curveFunctionField c
  have : Module.Finite k C := Module.Finite.of_finite
  exact congrArg Additive.ofMul (openCurveConstantEquiv_point (closedPointPlace d)
    (closedPointPlace c) (closedPointPlace_restrictConstants k c) x)

theorem curveConstantEquiv_cycles (a : ZeroCycle X) :
    curveConstantEquiv k c (curveCycles d a) = curveCycles c a := by
  rw [curveCycles, curveCycles, ZeroCycle.lift_apply, ZeroCycle.lift_apply,
    Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [map_zsmul, curveConstantEquiv_point]

end HigherDimensionalClassFieldTheory.Wiesend
