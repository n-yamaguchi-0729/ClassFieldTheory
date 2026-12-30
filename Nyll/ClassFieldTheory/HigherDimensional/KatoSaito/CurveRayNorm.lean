/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurvePush
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayBasis

/-! # Norms at the cohomology groups of individual ideal sheaves

The necessary inequality is on the pullback divisor, including ramification
multiplicities. A sufficiently deep ideal always exists on the source.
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

variable [IsDominant f] (I : Modulus i.opensRange) (J : Modulus j.opensRange)

local notation "M₀" => curvePlaceModulus e i I
local notation "h₀" => curvePlaceModulus_interior e i I
local notation "N₀" => curvePullbackModulus c b f h M₀
local notation "g₀" => curvePullbackModulus_interior c b f h M₀ h₀

theorem exists_source_modulus :
    ∃ n, N₀ ≤ curvePlaceModulus d j (boundaryPower V n) := by
  obtain ⟨n, _, hn⟩ := exists_le_nsmul_reducedBoundary c N₀ g₀
  exact ⟨n, hn.trans (curveRayModulus_le_boundaryPower d j n)⟩

variable (hle : curvePullbackModulus (j ≫ d) (i ≫ e) f h (curvePlaceModulus e i I) ≤
    curvePlaceModulus d j J)

/-- Norm on relative cohomology through the classical ray group. -/
def norm : Classes J.val 1 →+ Classes I.val 1 :=
  let r := curveRayTransition c («m» := N₀) (n := m J) hle
  let g := curveRayNorm c b f h M₀
  (rayCohomologyEquiv e i I).toAddMonoidHom.comp
    (g.comp (r.comp (rayCohomologyEquiv d j J).symm.toAddMonoidHom))

omit [LocallyOfFiniteType f] in
theorem norm_rayCohomologyEquiv (x : CurveRayClasses c (m J)) :
    norm d j e i f h I J hle (rayCohomologyEquiv d j J x) =
      rayCohomologyEquiv e i I (curveRayNorm c b f h M₀
        (curveRayTransition c («m» := N₀) (n := m J) hle x)) := by
  change rayCohomologyEquiv e i I (curveRayNorm c b f h M₀
    (curveRayTransition c («m» := N₀) (n := m J) hle
    ((rayCohomologyEquiv d j J).symm (rayCohomologyEquiv d j J x)))) = _
  rw [AddEquiv.symm_apply_apply]

theorem norm_stage (a : CurveClasses c) :
    norm d j e i f h I J hle (stage d j J a) = stage e i I (curvePush c b f h a) := by
  rw [stage_apply, norm_rayCohomologyEquiv, curveRayTransition_map c hle g₀ (hm J),
    curveRayNorm_curveRayMap c b f h M₀ h₀, stage_apply]

theorem projection_push (a : classGroup V 1) :
    projection U 1 I (push d j e i f h a) =
      norm d j e i f h I J hle (projection V 1 J a) := by
  obtain ⟨x, rfl⟩ := (classGroupEquiv d j).surjective a
  rw [push_classGroupEquiv, projection_classGroupEquiv, projection_classGroupEquiv, norm_stage]

theorem norm_cycle (a : ZeroCycle T) :
    let := LocallyOfFiniteType.jacobsonSpace b
    norm d j e i f h I J hle (projection V 1 J (cycle d j a)) =
      projection U 1 I (cycle e i (ZeroCycle.push f a)) := by
  intro jac
  rw [← projection_push, push_cycle]

theorem transition_norm {I' : Modulus U} {J' : Modulus V}
    (hi : I ≤ I') (hj : J ≤ J')
    (hle' : curvePullbackModulus c b f h (curvePlaceModulus e i I') ≤ m J')
    (a : Classes J.val 1) :
    transition (I := I.val) (J := I'.val) hi 1 (norm d j e i f h I J hle a) =
      norm d j e i f h I' J' hle' (transition (I := J.val) (J := J'.val) hj 1 a) := by
  obtain ⟨x, rfl⟩ := projection_surjective d j J a
  rw [← projection_push, transition_projection U 1 hi, transition_projection V 1 hj,
    ← projection_push]

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
