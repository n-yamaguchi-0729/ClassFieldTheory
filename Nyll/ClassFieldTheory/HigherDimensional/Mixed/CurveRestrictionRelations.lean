/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurvePointEquiv
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveRestrictionUnits
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModulusCohomology

/-! # Principal relations on a singular curve at the original modulus

A principal function congruent to one on the reduced closure at all
omitted points is a relation on the normalized curve with the same
ambient ideal. No additional power is needed. -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport CurveRestriction

attribute [local instance] isIntegral_integralComponentAt open_cycle_jacobson normalized_jacobson

variable {X : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local notation "r" C:max => CurveRestriction.ofFinite q (ClosedCurve.inclusion C)
  (ClosedCurve.model C)

variable [IsNoetherian X] [JacobsonSpace X] (c : PointOne X) (hc : c.val ∈ U)
    (I : Modulus U)

local notation "Z" => integralComponentAt c.val

include hc in
theorem curvePrincipalCycle_mem_modulusRelations (b : K (X.residueField c.val) 1)
    (h : ∀ z : closedPoints (Z).subscheme, (Z).subschemeι z.val ∉ U →
      (curveFunction c.val b).toMul ∈ DVR.principal (Z).subscheme.functionField
        ((I.val.comap (Z).subschemeι).stalkIdeal z.val)) :
    restrictCycle U (curvePrincipalCycle c (curveFunction c.val b)) ∈ modulusRelations q p I := by
  obtain ⟨C, he⟩ := (curvePointEquiv q p).surjective ⟨c, hc⟩
  have he' : CurveRestriction.curvePoint q C (r C) = c := congrArg Subtype.val he
  subst c
  let a := curveFunctionEquiv q C (r C) b
  have ha := curveFunctionEquiv_mem_openCongruences q C (r C) I b h
  have hp := restrictCurvePrincipalCycle q C (r C) a
  unfold a at hp
  rw [AddEquiv.symm_apply_apply] at hp
  rw [hp, modulusRelations_eq_curveKernels]
  apply AddSubgroup.mem_iSup_of_mem C
  exact ⟨_, cycleMap_ker_of_openCongruences C (r C) I a ha, rfl⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
