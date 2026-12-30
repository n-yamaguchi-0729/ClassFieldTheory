/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveCohomologyTransition
public import Nyll.ProCGroups.InverseSystems.AdditiveStageEquivalences

/-! # The inverse limit of the quotients of curve cohomology groups -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito ProCGroups.Abelian ProCGroups.InverseSystems
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete
attribute [local instance] instAddCommGroupAddInverseLimit

variable {X : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

open scoped DirectSum

local notation "r" C:max => CurveRestriction.ofFinite q (ClosedCurve.inclusion C)
  (ClosedCurve.model C)
local notation "Q" => modulusFamily q p
local notation "S" => modulusSystem q p

local notation "V" => (Modulus U)ᵒᵈ
local notation "M" i:max => OrderDual.ofDual i

/-- The inverse system built from first cohomology, using the
cohomological transition at every curve. -/
def curveCohomologySystem : InverseSystem (I := V) where
  X i := CurveCohomologyQuotient q p (M i)
  topologicalSpace _ := ⊥
  map {i j} a := curveCohomologyTransition q p (I := M j) (J := M i) a
  continuous_map {i j} a := by
    let : TopologicalSpace (CurveCohomologyQuotient q p (M i)) := ⊥
    let : TopologicalSpace (CurveCohomologyQuotient q p (M j)) := ⊥
    have : DiscreteTopology (CurveCohomologyQuotient q p (M j)) := ⟨rfl⟩
    exact continuous_of_discreteTopology
  map_id i := by
    funext a
    obtain ⟨x, rfl⟩ := curveCohomologyClass_surjective q p (M i) a
    exact curveCohomologyTransition_class q p (le_refl (M i)) x
  map_comp {i j k} a b := by
    funext z
    obtain ⟨x, rfl⟩ := curveCohomologyClass_surjective q p (M k) z
    refine (congrArg (curveCohomologyTransition q p (I := M j) (J := M i) a)
      (curveCohomologyTransition_class q p (I := M k) (J := M j) b x)).trans ?_
    exact (curveCohomologyTransition_class q p (I := M j) (J := M i) a x).trans
      (curveCohomologyTransition_class q p (I := M k) (J := M i) (a.trans b) x).symm

local notation "T" => curveCohomologySystem q p

instance (i : V) : AddCommGroup ((T).X i) :=
  inferInstanceAs (AddCommGroup (CurveCohomologyQuotient q p (M i)))

instance : IsAddGroupSystem (T) where
  map_zero {i j} a := map_zero (curveCohomologyTransition q p (I := M j) (J := M i) a)
  map_add {i j} a := map_add (curveCohomologyTransition q p (I := M j) (J := M i) a)
  map_neg {i j} a := map_neg (curveCohomologyTransition q p (I := M j) (J := M i) a)

instance (i : V) : DiscreteTopology ((T).X i) := ⟨rfl⟩

variable [IsIntegral U.toScheme] [IsDominant p] (hU : IsRegular U.toScheme)

/-- Change presentations at one stage. -/
def curveCohomologyStage (i : V) : (T).X i ≃ₜ+ (S).X i where
  toAddEquiv := curveCohomologyEquiv q p hU (M i)
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

theorem curveCohomologyStage_class (i : V) (x : CurveCycleSum p) :
    curveCohomologyStage q p hU i (curveCohomologyClass q p (M i) x) =
      (Q).map i (sumCurvePush p x) :=
  sumCurveClass_cycleMap q p (M i) x

theorem curveCohomologyStage_natural {i j : V} (a : i ≤ j) (x : (T).X j) :
    curveCohomologyStage q p hU i ((T).map a x) =
      (S).map a (curveCohomologyStage q p hU j x) := by
  obtain ⟨y, rfl⟩ := curveCohomologyClass_surjective q p (M j) x
  exact ((congrArg (curveCohomologyStage q p hU i)
    (curveCohomologyTransition_class q p (I := M j) (J := M i) a y)).trans
      (curveCohomologyStage_class q p hU i y)).trans
        (congrArg ((S).map a) (curveCohomologyStage_class q p hU j y)).symm

/-- A topological comparison of the two inverse limits. -/
def curveCohomologyLimitEquiv : (T).inverseLimit ≃ₜ+ (S).inverseLimit :=
  (T).addEquivOfStages (S) (curveCohomologyStage q p hU) (curveCohomologyStage_natural q p hU)

theorem projection_curveCohomologyLimitEquiv (i : V) (x : (T).inverseLimit) :
    (S).projection i (curveCohomologyLimitEquiv q p hU x) =
      curveCohomologyStage q p hU i ((T).projection i x) := rfl

theorem projection_curveCohomologyLimitEquiv_symm (i : V) (x : (S).inverseLimit) :
    (T).projection i ((curveCohomologyLimitEquiv q p hU).symm x) =
      (curveCohomologyStage q p hU i).symm ((S).projection i x) := rfl

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
