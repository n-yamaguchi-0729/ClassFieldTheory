/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveNormalizationFunction

/-! # Relations from an arbitrary finite normalization

The congruences may be tested on any finite normalization of a curve.
The pulled back modulus is unchanged when comparing it with the
chosen completion of the curve in the open. -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport CurveRestriction

attribute [local instance] isIntegral_integralComponentAt open_cycle_jacobson normalized_jacobson

variable {X Y : Scheme.{u}} [IsIntegral Y] [IsNormal Y] {U : X.Opens}
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    [IsNoetherian X] [JacobsonSpace X]

section Completion

variable (C : ClosedCurve p) {m : CurveModel C.normalized} (r : CurveRestriction C.inclusion m)

local notation "c" => CurveRestriction.curvePoint q C r
local notation "Z" => integralComponentAt (Subtype.val (c))
local notation "g" => curveProjection q C r
local notation "W" => Scheme.Hom.opensRange r.embedding

omit [JacobsonSpace X] [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] in
theorem curveFunctionEquiv_mem_of_normalization (I : Modulus U)
    (f : Y ⟶ (Z).subscheme) [IsFinite f] (hb : IsBirational f)
    (a : K (X.residueField (c).val) 1)
    (h : ∀ y : closedPoints Y, (f ≫ (Z).subschemeι) y.val ∉ U →
      (normalizedCurveFunction (c) f hb a).toMul ∈
        DVR.principal Y.functionField ((I.val.comap (f ≫ (Z).subschemeι)).stalkIdeal y.val)) :
    curveFunctionEquiv q C r a ∈ openCongruences W (r.inducedModulus I).val := by
  have : IsNoetherian (Z).subscheme := LocallyOfFiniteType.isNoetherian (Z).subschemeι
  rw [curveFunctionEquiv_map, ← curveProjection_inducedModulus q C r I,
    Scheme.IdealSheafData.comap_comp]
  apply AddSubgroup.mem_iInf.mpr
  intro z
  apply stalkCongruence_of_finite_normalization f hb (g) (curveProjection_isBirational q C r)
  intro y hy
  rw [← normalizedCurveFunction_mem_principal_iff (c) I f hb]
  apply h y
  rw [Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply, curveProjection_subschemeι]
  exact fun he => z.property (r.preimage_open.le he)

end Completion

variable (c : PointOne X) (hu : c.val ∈ U) (I : Modulus U)
    (f : Y ⟶ (integralComponentAt c.val).subscheme) [IsFinite f] (hb : IsBirational f)

local notation "Z" => integralComponentAt c.val
local notation "r" C:max => CurveRestriction.ofFinite q (ClosedCurve.inclusion C)
  (ClosedCurve.model C)

include hu in
theorem curvePrincipalCycle_mem_modulusRelations_of_normalization
    (b : K (X.residueField c.val) 1)
    (h : ∀ y : closedPoints Y, (f ≫ (Z).subschemeι) y.val ∉ U →
      (normalizedCurveFunction c f hb b).toMul ∈
        DVR.principal Y.functionField ((I.val.comap (f ≫ (Z).subschemeι)).stalkIdeal y.val)) :
    restrictCycle U (curvePrincipalCycle c (curveFunction c.val b)) ∈ modulusRelations q p I := by
  obtain ⟨C, he⟩ := (curvePointEquiv q p).surjective ⟨c, hu⟩
  have he' : CurveRestriction.curvePoint q C (r C) = c := congrArg Subtype.val he
  subst c
  let a := curveFunctionEquiv q C (r C) b
  have ha := curveFunctionEquiv_mem_of_normalization q p C (r C) I f hb b h
  have hp := restrictCurvePrincipalCycle q C (r C) a
  unfold a at hp
  rw [AddEquiv.symm_apply_apply] at hp
  rw [hp, modulusRelations_eq_curveKernels]
  apply AddSubgroup.mem_iSup_of_mem C
  exact ⟨_, cycleMap_ker_of_openCongruences C (r C) I a ha, rfl⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
