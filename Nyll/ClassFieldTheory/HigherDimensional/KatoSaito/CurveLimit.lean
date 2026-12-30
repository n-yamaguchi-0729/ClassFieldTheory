/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveStage

/-! # The Kato–Saito inverse limit and the class group of the original curve

The ray maps keep the integral degree. The compactness argument is made on
the first kernel, so it does not require compactness of the class group.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicCurve
open EtaleFundamentalGroups.Inertia

namespace HigherDimensionalClassFieldTheory.KatoSaito.Curve

open Wiesend ProCGroups.InverseSystems Topology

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

include d in
omit [IsIntegral D] [SmoothOfRelativeDimension 1 d] [Finite k] in
theorem noetherian_model : IsNoetherian D := by
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian d
  have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace d
  exact ⟨⟩

/-- Projection to every boundary thickening, with the actual curve class topology. -/
def powerComparison : CurveClasses c ≃ₜ+ (S).inverseLimit := by
  have := totallyDisconnected_curveClasses c
  have : ∀ n, DiscreteTopology ((S).X n) :=
    fun n => inferInstanceAs (DiscreteTopology (Classes (B n).val 1))
  exact rayLiftEquiv (S) (fun n => stage d j (B n)) (stage_compatible d j)
    (fun n => stage_surjective d j (B n)) (stage_compact_ker d j (B 0)) (stage_cofinal d j)

theorem powerComparison_apply (a : CurveClasses c) (n : ℕ) :
    (S).projection n (powerComparison d j a) = stage d j (B n) a := rfl

/-- Bidirectional comparison between the completed local-field presentation
of the curve and the inverse limit of relative Nisnevich cohomology. -/
def classGroupEquiv : CurveClasses c ≃ₜ+ classGroup V 1 :=
  let _ := noetherian_model d
  (powerComparison d j).trans (powerEquiv V 1).symm

theorem projection_classGroupEquiv (I : Modulus V) (a : CurveClasses c) :
    projection V 1 I (classGroupEquiv d j a) = stage d j I a := by
  have := noetherian_model d
  obtain ⟨n, hn⟩ := boundaryPower_cofinal V I
  rw [← transition_projection V 1 hn, classGroupEquiv, ContinuousAddEquiv.trans_apply,
    powerEquiv_symm_apply, powerComparison_apply, transition_stage d j hn]

theorem stage_classGroupEquiv_symm (I : Modulus V) (x : classGroup V 1) :
    stage d j I ((classGroupEquiv d j).symm x) = projection V 1 I x := by
  rw [← projection_classGroupEquiv, ContinuousAddEquiv.apply_symm_apply]

theorem classGroupEquiv_symm_ray (I : Modulus V) (x : classGroup V 1) :
    curveRayMap c (m I) (hm I) ((classGroupEquiv d j).symm x) =
      (rayCohomologyEquiv d j I).symm (projection V 1 I x) :=
  (rayCohomologyEquiv d j I).eq_symm_apply.mpr (stage_classGroupEquiv_symm d j I x)

include d in
/-- Each relative cohomology class lifts to the full inverse limit. -/
theorem projection_surjective (I : Modulus V) : Function.Surjective (projection V 1 I) := by
  intro b
  obtain ⟨a, ha⟩ := stage_surjective d j I b
  exact ⟨classGroupEquiv d j a, (projection_classGroupEquiv d j I a).trans ha⟩

/-- Identification with the tower of classical ray groups, including degree. -/
def rayLimitEquiv : classGroup V 1 ≃ₜ+ (curveRaySystem c).inverseLimit :=
  (classGroupEquiv d j).symm.trans (curveRayLimitEquiv c)

theorem rayLimitEquiv_projection (x : classGroup V 1) (n : ℕ) :
    (curveRaySystem c).projection n (rayLimitEquiv d j x) =
      curveRayProjection c n ((classGroupEquiv d j).symm x) := rfl

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
