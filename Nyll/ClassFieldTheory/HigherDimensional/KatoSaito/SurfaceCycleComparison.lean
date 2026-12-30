/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceCurveEquiv
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveCohomologyCycles

/-! # Transporting interior cycles between the curve and surface presentations -/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

open Wiesend.Mixed MilnorSupport

variable {X : Scheme.{u}} {U : X.Opens} [IsIntegral X]
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (hd : topologicalKrullDim X = 2)
    [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    (hU : IsRegular U.toScheme)

open Topology ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable [IsIntegral U.toScheme] [IsDominant p]
    (hA : MilnorSupport.HasCommonAffine X)
    {L : Type v} [Field L] [NumberField L] [NumberField.IsTotallyComplex L]
    (ι : L →+* U.toScheme.functionField)

local notation "E" => curveEquiv q p hd hU hA ι

@[simp]
theorem curveEquiv_cycle (a : ZeroCycle U.toScheme) :
    (E) (curveCohomologyCycle q p hU a) = cycle q hd hU a := by
  change commonEquiv q p hd hU hA ι
    (curveCohomologyLimitEquiv q p hU (curveCohomologyCycle q p hU a)) = _
  rw [curveCohomologyLimitEquiv_cycle, commonEquiv_classOf]

@[simp]
theorem curveEquiv_symm_cycle (a : ZeroCycle U.toScheme) :
    (E).symm (cycle q hd hU a) = curveCohomologyCycle q p hU a :=
  (E).symm_apply_eq.mpr (curveEquiv_cycle q p hd hU hA ι a).symm

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
