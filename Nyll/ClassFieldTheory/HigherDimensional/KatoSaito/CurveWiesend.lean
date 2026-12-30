/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveLimit
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveComparison

/-! # Wiesend classes, cycles and degree in the curve comparison -/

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

/-- From the presentation by all closed curves to the cohomological group. -/
def wiesendEquiv : Wiesend.Classes c ≃ₜ+ classGroup V 1 :=
  (curveEquiv c).trans (classGroupEquiv d j)

/-- The cycle map, defined through the ray divisor presentations. -/
def cycle : ZeroCycle T →+ classGroup V 1 :=
  (classGroupEquiv d j).toAddMonoidHom.comp (curveCycles c)

theorem cycle_apply (a : ZeroCycle T) :
    cycle d j a = classGroupEquiv d j (curveCycles c a) := rfl

theorem wiesendEquiv_cycles (a : ZeroCycle T) :
    wiesendEquiv d j (cycles c a) = cycle d j a := by
  rw [wiesendEquiv, ContinuousAddEquiv.trans_apply, curveEquiv_cycles, cycle_apply]

theorem wiesendEquiv_symm_cycle (a : ZeroCycle T) :
    (wiesendEquiv d j).symm (cycle d j a) = cycles c a :=
  (wiesendEquiv d j).symm_apply_eq.mpr (wiesendEquiv_cycles d j a).symm

theorem dense_cycle : DenseRange (cycle d j) :=
  (classGroupEquiv d j).surjective.denseRange.comp (curveCycles_dense c)
    (classGroupEquiv d j).continuous

theorem projection_cycle (I : Modulus V) (a : ZeroCycle T) :
    projection V 1 I (cycle d j a) =
      rayCohomologyEquiv d j I (curveRayMap c (m I) (hm I) (curveCycles c a)) := by
  rw [cycle_apply, projection_classGroupEquiv, stage_apply]

theorem projection_cycle_surjective (I : Modulus V) :
    Function.Surjective ((projection V 1 I).comp (cycle d j)) :=
  denseRange_discrete.mp ((projection_surjective d j I).denseRange.comp
    (dense_cycle d j) (continuous_projection V 1 I))

/-- The original integer degree on the limit. -/
def degree : classGroup V 1 →ₜ+ ℤ where
  toAddMonoidHom := (curveDegree c).comp (classGroupEquiv d j).symm.toAddMonoidHom
  continuous_toFun := (continuous_curveDegree c).comp (classGroupEquiv d j).symm.continuous

theorem degree_classGroupEquiv (a : CurveClasses c) :
    degree d j (classGroupEquiv d j a) = curveDegree c a :=
  congrArg (curveDegree c) ((classGroupEquiv d j).symm_apply_apply a)

theorem degree_cycle (a : ZeroCycle T) : degree d j (cycle d j a) = ZeroCycle.degree c a := by
  rw [cycle_apply, degree_classGroupEquiv]
  exact DFunLike.congr_fun (curveDegree_cycles c) a

theorem degree_wiesendEquiv (a : Wiesend.Classes c) :
    degree d j (wiesendEquiv d j a) = Wiesend.degree c a := by
  rw [wiesendEquiv, ContinuousAddEquiv.trans_apply, degree_classGroupEquiv, curveEquiv_degree]

/-- The map from the henselian class group uses its original subspace topology. -/
def henselianClass : henselianCurveClasses c →ₜ+ classGroup V 1 where
  toAddMonoidHom := (classGroupEquiv d j).toAddMonoidHom.comp (henselianCurveClasses c).subtype
  continuous_toFun := (classGroupEquiv d j).continuous.comp continuous_subtypeVal

theorem rayLimitEquiv_henselianClass (a : henselianCurveClasses c) :
    rayLimitEquiv d j (henselianClass d j a) = henselianCurveRayLift c a := by
  change curveRayLimitEquiv c ((classGroupEquiv d j).symm (classGroupEquiv d j a.val)) = _
  rw [ContinuousAddEquiv.symm_apply_apply]
  rfl

theorem dense_henselianClass : DenseRange (henselianClass d j) :=
  (classGroupEquiv d j).surjective.denseRange.comp
    (dense_henselianCurveClasses c).denseRange_subtypeVal (classGroupEquiv d j).continuous

theorem isEmbedding_henselianClass : IsEmbedding (henselianClass d j) :=
  (classGroupEquiv d j).toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
