/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveRay
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.PowerComparison
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayLimit

/-! # The natural maps from the curve class group to relative cohomology -/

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

/-- Reduction of the full curve class group to an ideal sheaf modulus. -/
def stage (I : Modulus V) : CurveClasses c →ₜ+ Classes I.val 1 where
  toAddMonoidHom :=
    (rayCohomologyEquiv d j I).toAddMonoidHom.comp (curveRayMap c (m I) (hm I))
  continuous_toFun :=
    (show Continuous (rayCohomologyEquiv d j I) from continuous_of_discreteTopology).comp
      (isQuotientMap_curveRayMap c (m I) (hm I)).continuous

theorem stage_apply (I : Modulus V) (a : CurveClasses c) :
    stage d j I a = rayCohomologyEquiv d j I (curveRayMap c (m I) (hm I) a) := rfl

theorem stage_surjective (I : Modulus V) : Function.Surjective (stage d j I) :=
  (rayCohomologyEquiv d j I).surjective.comp
    (isQuotientMap_curveRayMap c (m I) (hm I)).surjective

theorem stage_eq_zero_iff (I : Modulus V) (a : CurveClasses c) :
    stage d j I a = 0 ↔ a ∈ curveRayUnits c (m I) := by
  rw [stage_apply, (rayCohomologyEquiv d j I).map_eq_zero_iff,
    ← curveRayMap_ker c (m I) (hm I)]
  rfl

theorem stage_ker (I : Modulus V) :
    (stage d j I).toAddMonoidHom.ker = curveRayUnits c (m I) :=
  AddSubgroup.ext (stage_eq_zero_iff d j I)

theorem transition_stage {I J : Modulus V} (h : I ≤ J) (a : CurveClasses c) :
    transition (I := I.val) (J := J.val) h 1 (stage d j I a) = stage d j J a := by
  rw [stage_apply, stage_apply, transition_rayCohomologyEquiv d j h,
    curveRayTransition_map c _ (hm J) (hm I)]

theorem stage_compatible : (S).CompatibleMaps (fun n => stage d j (B n)) :=
  fun _ _ h => funext (transition_stage d j (boundaryPower_mono V h))

theorem stage_compact_ker (I : Modulus V) :
    IsCompact ((stage d j I).toAddMonoidHom.ker : Set (CurveClasses c)) := by
  rw [stage_ker]
  exact isCompact_curveRayUnits c _

theorem stage_cofinal :
    ∀ U ∈ 𝓝 (0 : CurveClasses c), ∃ n, ∀ a, stage d j (B n) a = 0 → a ∈ U := by
  intro U hU
  obtain ⟨n, hn⟩ := cofinal_curveRayProjection c U hU
  refine ⟨n, fun a ha => hn a ((curveRayProjection_eq_zero c n a).mpr ?_)⟩
  exact curveRayUnits_antitone c (curveRayModulus_le_boundaryPower d j n)
    ((stage_eq_zero_iff d j (B n) a).mp ha)

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
