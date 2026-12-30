/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModulusCohomology
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveCycleSum

/-! # Relations among cohomology classes on different curves

Take the sum of the first relative Nisnevich groups on all completed
curves. At a fixed ambient ideal the only additional relations come
from families of curve cycles whose total pushforward vanishes.
-/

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

/-- Finite sums of classes on the completed curves. -/
abbrev CurveCohomologySum (I : Modulus U) :=
  ⨁ C : ClosedCurve p, KatoSaito.Classes ((r C).inducedModulus I).val 1

/-- Take the cohomology class on each curve. -/
def sumCurveCycleMap (I : Modulus U) : CurveCycleSum p →+ CurveCohomologySum q p I :=
  DirectSum.map fun C : ClosedCurve p => (r C).cycleMap I

omit [LocallyOfFiniteType p] in
theorem sumCurveCycleMap_surjective (I : Modulus U) :
    Function.Surjective (sumCurveCycleMap q p I) :=
  (DirectSum.map_surjective _).mpr fun C => (r C).cycleMap_surjective I

/-- Push forward a finite family of first cohomology classes. -/
def sumCurveClass (I : Modulus U) :
    CurveCohomologySum q p I →+ (S).X (OrderDual.toDual I) :=
  DirectSum.toAddMonoid (modulusCurveClass q p I)

theorem sumCurveClass_comp (I : Modulus U) :
    (sumCurveClass q p I).comp (sumCurveCycleMap q p I) =
      ((Q).map (OrderDual.toDual I)).comp (sumCurvePush p) := by
  apply DirectSum.addHom_ext
  intro C a
  rw [AddMonoidHom.comp_apply, sumCurveCycleMap, DirectSum.map_of, sumCurveClass,
    DirectSum.toAddMonoid_of, modulusCurveClass_cycleMap, AddMonoidHom.comp_apply, sumCurvePush_of]

theorem sumCurveClass_cycleMap (I : Modulus U) (a : CurveCycleSum p) :
    sumCurveClass q p I (sumCurveCycleMap q p I a) =
      (Q).map (OrderDual.toDual I) (sumCurvePush p a) :=
  DFunLike.congr_fun (sumCurveClass_comp q p I) a

theorem sumCurvePush_ker_cycleMap (I : Modulus U) :
    (sumCurveCycleMap q p I).ker.map (sumCurvePush p) = modulusRelations q p I := by
  apply le_antisymm
  · refine le_trans ?_ (modulusFamily_ker q p (OrderDual.toDual I)).le
    rintro _ ⟨a, ha, rfl⟩
    rw [AddMonoidHom.mem_ker, ← sumCurveClass_cycleMap, AddMonoidHom.mem_ker.mp ha, map_zero]
  rw [modulusRelations_eq_curveKernels]
  apply iSup_le
  rintro C _ ⟨a, ha, rfl⟩
  refine ⟨DirectSum.of _ C a, ?_, sumCurvePush_of p C a⟩
  apply AddMonoidHom.mem_ker.mpr
  rw [sumCurveCycleMap, DirectSum.map_of, AddMonoidHom.mem_ker.mp ha,
    map_zero]

theorem sumCurveClass_ker (I : Modulus U) :
    (sumCurveClass q p I).ker = (sumCurvePush p).ker.map (sumCurveCycleMap q p I) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨x, rfl⟩ := sumCurveCycleMap_surjective q p I z
    rw [AddMonoidHom.mem_ker, sumCurveClass_cycleMap, ← AddMonoidHom.mem_ker,
      modulusFamily_ker, OrderDual.ofDual_toDual, ← sumCurvePush_ker_cycleMap] at hz
    obtain ⟨y, hy, he⟩ := hz
    exact ⟨x - y, AddMonoidHom.mem_ker.mpr (by rw [map_sub, he, sub_self]),
      by rw [map_sub, AddMonoidHom.mem_ker.mp hy, sub_zero]⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [AddMonoidHom.mem_ker, sumCurveClass_cycleMap, AddMonoidHom.mem_ker.mp hx, map_zero]

variable [IsIntegral U.toScheme] [IsDominant p] (hU : IsRegular U.toScheme)

include hU in
theorem sumCurveClass_surjective (I : Modulus U) :
    Function.Surjective (sumCurveClass q p I) := by
  intro z
  obtain ⟨a, rfl⟩ := modulusFamily_surjective q p (OrderDual.toDual I) z
  obtain ⟨b, rfl⟩ := sumCurvePush_surjective p hU a
  exact ⟨_, sumCurveClass_cycleMap q p I b⟩

include hU in
/-- The common-modulus quotient as a quotient of first cohomology groups. -/
def curveCohomologyEquiv (I : Modulus U) :
    (CurveCohomologySum q p I ⧸ (sumCurvePush p).ker.map (sumCurveCycleMap q p I)) ≃+
      (S).X (OrderDual.toDual I) :=
  QuotientAddGroup.liftEquiv _ (sumCurveClass_surjective q p hU I) (sumCurveClass_ker q p I).symm

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
