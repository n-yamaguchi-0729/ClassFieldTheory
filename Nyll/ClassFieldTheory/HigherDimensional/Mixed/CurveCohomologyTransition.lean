/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveCohomologySum

/-! # The change of ideal on sums of curve cohomology groups -/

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

variable {I J : Modulus U}

/-- Change the modulus on each curve by the induced morphism of sheaves. -/
def sumCurveTransition (h : I ≤ J) :
    CurveCohomologySum q p I →+ CurveCohomologySum q p J :=
  DirectSum.map fun C : ClosedCurve p =>
    transition (I := ((r C).inducedModulus I).val) (J := ((r C).inducedModulus J).val)
      ((r C).inducedModulus_mono h) 1

omit [LocallyOfFiniteType p] in
theorem sumCurveTransition_comp (h : I ≤ J) :
    (sumCurveTransition q p h).comp (sumCurveCycleMap q p I) = sumCurveCycleMap q p J := by
  apply DirectSum.addHom_ext
  intro C a
  rw [AddMonoidHom.comp_apply, sumCurveCycleMap, DirectSum.map_of, sumCurveTransition,
    DirectSum.map_of, CurveRestriction.transition_cycleMap _ h, sumCurveCycleMap,
    DirectSum.map_of]

omit [LocallyOfFiniteType p] in
theorem sumCurveTransition_cycleMap (h : I ≤ J) (x : CurveCycleSum p) :
    sumCurveTransition q p h (sumCurveCycleMap q p I x) = sumCurveCycleMap q p J x :=
  DFunLike.congr_fun (sumCurveTransition_comp q p h) x

/-- Identify two finite sums whenever representatives have the same
total zero cycle on the open. -/
abbrev CurveCohomologyQuotient (I : Modulus U) :=
  CurveCohomologySum q p I ⧸ (sumCurvePush p).ker.map (sumCurveCycleMap q p I)

/-- A family of zero cycles gives a class by the curve comparison,
independently of any regularity or characteristic condition on the open. -/
def curveCohomologyClass (I : Modulus U) :
    CurveCycleSum p →+ CurveCohomologyQuotient q p I :=
  (QuotientAddGroup.mk' _).comp (sumCurveCycleMap q p I)

theorem curveCohomologyClass_surjective (I : Modulus U) :
    Function.Surjective (curveCohomologyClass q p I) :=
  (QuotientAddGroup.mk'_surjective _).comp (sumCurveCycleMap_surjective q p I)

/-- The transition on the quotient is induced by changes of ideal on
first Nisnevich cohomology. -/
def curveCohomologyTransition (h : I ≤ J) :
    CurveCohomologyQuotient q p I →+ CurveCohomologyQuotient q p J :=
  QuotientAddGroup.map _ _ (sumCurveTransition q p h) (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (sumCurveTransition_cycleMap q p h x).symm⟩)

theorem curveCohomologyTransition_class (h : I ≤ J) (x : CurveCycleSum p) :
    curveCohomologyTransition q p h (curveCohomologyClass q p I x) =
      curveCohomologyClass q p J x :=
  congrArg (QuotientAddGroup.mk' _) (sumCurveTransition_cycleMap q p h x)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
