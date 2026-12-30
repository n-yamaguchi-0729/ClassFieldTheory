/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurvePointDivisor
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveWiesend
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ModulusDivisorsPoint

/-! # Agreement of the two cycle maps on an open smooth curve -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Curve

attribute [local instance] Scheme.smallNisnevichGrothendieck

open EtaleFundamentalGroups TopologicalSpace

open AlgebraicCurve EtaleFundamentalGroups.Inertia Wiesend.Mixed IsLocalRing

attribute [local instance] isDominant_fromSpecStalk_genericPoint
attribute [local instance] Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] {D T : Scheme.{u}} [IsIntegral D] [IsIntegral T]
    (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : T ⟶ D) [IsOpenImmersion j] [IsCurve k (j ≫ d)]
    (I : Modulus j.opensRange)

local notation "E" => openSourcePlaceEquiv d j
local notation "K" => T.functionField
open FunctionField.RayClass Wiesend

local notation "β₀" => RingHom.toAlgebra (baseToFunctionField (j ≫ d))
local notation "V" => j.opensRange
local notation "m₀" => curvePlaceModulus d j I
variable [SmoothOfRelativeDimension 1 (j ≫ d)]

variable [Finite k]

local notation "c" => j ≫ d
local notation "v" => closedPointPlace (j ≫ d)
local notation "g" => Scheme.Hom.isoOpensRange j
local notation "y" x:max => Scheme.Hom.onClosedPoints (Scheme.Opens.ι j.opensRange) x

/-- A uniformizer in the idèle class presentation gives the positive
generator of cohomology with supports in the coniveau presentation. -/
theorem projection_cycle_interior (x : closedPoints T) :
    let _ := LocallyOfFiniteType.isNoetherian d
    let _ := isNormal_of_isRegular D (isRegular_of_smooth_over_field d)
    let _ := LocallyOfFiniteType.jacobsonSpace d
    let _ := LocallyOfFiniteType.jacobsonSpace j.opensRange.ι
    projection V 1 I (cycle d j (ZeroCycle.point x)) =
      interiorCycle (curvePointDegree (curve_height d)) I
        (ZeroCycle.point ((g).hom.onClosedPoints x)) := by
  intro hn hr hj ho
  let _ : Algebra k K := β₀
  let _ := curveFunctionField c
  let u := (g).hom.onClosedPoints x
  have he : E (y u) = v x := by
    have hy : y u = openClosedPoint d j x := by
      apply Subtype.ext
      change ((g).hom ≫ j.opensRange.ι) x.val = j x.val
      rw [Scheme.Hom.isoOpensRange_hom_ι]
    rw [hy]
    exact openSourcePlaceEquiv_openClosedPoint d j x
  obtain ⟨t, ht⟩ := (v x).exists_ord_eq_one
  have ht' : t ≠ 0 := by
    intro h
    rw [h, Place.ord_zero] at ht
    exact zero_ne_one ht
  let a := Units.mk0 t ht'
  have hc := cohomologyEquiv_modulusPoint d j I u a
  rw [he, show (v x).ord a.val = 1 from ht, one_smul] at hc
  rw [projection_cycle, curveCycles_point, rayCohomologyEquiv_map]
  change cohomologyEquiv d j I (Additive.ofMul (modulusReduction v m₀
    (curvePlaceModulus_interior d j I) (openCurvePoint v x))) = _
  rw [modulusReduction_point _ _ _ x a ht]
  exact hc

/-- The cycle map agrees on all divisors, before imposing any
principal relations, with the compatible coniveau maps. -/
theorem cycle_eq_interiorCycleLimit :
    let _ := LocallyOfFiniteType.isNoetherian d
    let _ := isNormal_of_isRegular D (isRegular_of_smooth_over_field d)
    let _ := LocallyOfFiniteType.jacobsonSpace d
    let _ := LocallyOfFiniteType.jacobsonSpace j.opensRange.ι
    cycle d j =
      (interiorCycleLimit (curvePointDegree (curve_height d))).comp (ZeroCycle.push (g).hom) := by
  intro hn hr hj ho
  apply ZeroCycle.hom_ext
  intro x
  apply classGroup_ext
  intro J
  rw [AddMonoidHom.comp_apply, ZeroCycle.push_point,
    Stacks.Chow.residueDegree_eq_one_of_isPreimmersion, one_smul,
    projection_interiorCycleLimit]
  exact projection_cycle_interior d j J x

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
