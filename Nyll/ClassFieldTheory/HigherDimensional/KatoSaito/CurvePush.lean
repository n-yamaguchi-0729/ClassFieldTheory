/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClassicalNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveNorm

/-! # Pushforward on cohomological curve class groups

The extension of cycle pushforward to the whole group is unique by density.
For finite maps it agrees with the norm on the Wiesend presentation.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicCurve
open EtaleFundamentalGroups.Inertia

namespace HigherDimensionalClassFieldTheory.KatoSaito.Curve

open Wiesend ProCGroups.InverseSystems Topology AlgebraicGeometry.FiniteEtale

attribute [local instance] IsVariety.toIsIntegral curveRayAddCommGroup
  discreteTopology_curveRayClasses instAddCommGroupAddInverseLimit

variable {k : Type u} [Field k] {D T : Scheme.{u}} [IsIntegral D] [IsIntegral T]
    (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : T ⟶ D) [IsOpenImmersion j] [IsCurve k (j ≫ d)]
    [SmoothOfRelativeDimension 1 (j ≫ d)]

variable [Finite k]

local notation "V" => j.opensRange
local notation "c" => j ≫ d
local notation "m" I:max => curvePlaceModulus d j I
local notation "hm" I:max => curvePlaceModulus_interior d j I
local notation "B" => boundaryPower V
local notation "S" => powerSystem V 1

variable {E Y : Scheme.{u}} [IsIntegral E] [IsIntegral Y]
    (e : E ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 e] [IsProper e]
    (i : Y ⟶ E) [IsOpenImmersion i] [IsCurve k (i ≫ e)]
    [SmoothOfRelativeDimension 1 (i ≫ e)]
    (f : T ⟶ Y) [LocallyOfFiniteType f] (h : f ≫ i ≫ e = j ≫ d)

local notation "b" => i ≫ e
local notation "U" => i.opensRange
local notation "L" => T.functionField
local notation "K" => Y.functionField

/-- Pushforward through the ray divisor comparison. -/
def push : classGroup V 1 →ₜ+ classGroup U 1 where
  toAddMonoidHom := (classGroupEquiv e i).toAddMonoidHom.comp
    ((curvePush c b f h).comp (classGroupEquiv d j).symm.toAddMonoidHom)
  continuous_toFun := (classGroupEquiv e i).continuous.comp
    ((continuous_curvePush c b f h).comp (classGroupEquiv d j).symm.continuous)

theorem push_classGroupEquiv (a : CurveClasses c) :
    push d j e i f h (classGroupEquiv d j a) =
      classGroupEquiv e i (curvePush c b f h a) := by
  change classGroupEquiv e i (curvePush c b f h ((classGroupEquiv d j).symm _)) = _
  rw [ContinuousAddEquiv.symm_apply_apply]

theorem push_cycle (a : ZeroCycle T) :
    let := LocallyOfFiniteType.jacobsonSpace b
    push d j e i f h (cycle d j a) = cycle e i (ZeroCycle.push f a) := by
  intro jac
  rw [cycle_apply, push_classGroupEquiv, curvePush_cycles, cycle_apply]

theorem push_unique (g : classGroup V 1 →ₜ+ classGroup U 1)
    (hg : ∀ a, g (cycle d j a) = push d j e i f h (cycle d j a)) :
    g = push d j e i f h := by
  exact DFunLike.coe_injective ((dense_cycle d j).equalizer g.continuous
    (push d j e i f h).continuous (funext hg))

theorem push_wiesendEquiv (a : Wiesend.Classes c) :
    push d j e i f h (wiesendEquiv d j a) = wiesendEquiv e i (mapClasses c b f h a) := by
  rw [wiesendEquiv, wiesendEquiv, ContinuousAddEquiv.trans_apply, ContinuousAddEquiv.trans_apply,
    push_classGroupEquiv, curveEquiv_mapClasses]

theorem push_wiesendNorm [IsFinite f] (a : Wiesend.Classes c) :
    push d j e i f h (wiesendEquiv d j a) = wiesendEquiv e i (Wiesend.push c b f h a) := by
  rw [push_wiesendEquiv, mapClasses_eq_push_curve]

theorem push_henselianClass (a : henselianCurveClasses c) :
    push d j e i f h (henselianClass d j a) =
      henselianClass e i (henselianCurvePush c b f h a) :=
  push_classGroupEquiv d j e i f h a.val

theorem degree_push (x : classGroup V 1) :
    degree e i (push d j e i f h x) = degree d j x := by
  obtain ⟨a, rfl⟩ := (wiesendEquiv d j).surjective x
  rw [push_wiesendEquiv, degree_wiesendEquiv, degree_wiesendEquiv, degree_mapClasses]

theorem reciprocity_push {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
    (z : Spec (.of Ω) ⟶ T) (y : Spec (.of Ω') ⟶ Y) (x : classGroup V 1) :
    abelianFundamentalGroupHom z f y (reciprocity d j z x).toMul =
      (reciprocity e i y (push d j e i f h x)).toMul := by
  obtain ⟨a, rfl⟩ := (classGroupEquiv d j).surjective x
  rw [push_classGroupEquiv, reciprocity_classGroupEquiv, reciprocity_classGroupEquiv]
  exact curveArtin_push c z b f h y a

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
