/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveCohomologySystem
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModulusReciprocity

/-! # Reciprocity from first cohomology of the completed curves

Every stage uses one ideal on the ambient compactification. The sum
of the relative first cohomology groups is taken modulo relations
on zero cycles before passing to the inverse limit.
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

local notation "V" => (Modulus U)ᵒᵈ
local notation "M" i:max => OrderDual.ofDual i
local notation "T" => curveCohomologySystem q p

/-- A compatible family obtained by sending cycle representatives
to first cohomology on their respective curves at every modulus. -/
def curveCohomologyClassOf : CurveCycleSum p →+ (T).inverseLimit where
  toFun a := ⟨fun i => curveCohomologyClass q p (M i) a, fun i j h =>
    curveCohomologyTransition_class q p (I := M j) (J := M i) h a⟩
  map_zero' := (T).ext fun i => map_zero (curveCohomologyClass q p (M i))
  map_add' x y := (T).ext fun i => map_add (curveCohomologyClass q p (M i)) x y

open scoped HigherDimensionalClassFieldTheory.KatoSaito.ModulusIndex

variable [IsIntegral U.toScheme] [IsDominant p]
    {F : Type v} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (e : F →+* U.toScheme.functionField) (hU : IsRegular U.toScheme)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ U.toScheme)

local notation "B" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))

include hU in
theorem finite_curveCohomologyQuotient (I : Modulus U) :
    Finite (CurveCohomologyQuotient q p I) := by
  have : Finite ((S).X (OrderDual.toDual I)) := finite_modulusQuotient q p hU I
  exact Finite.of_injective _ (curveCohomologyEquiv q p hU I).injective

theorem curveCohomologyLimitEquiv_classOf (x : CurveCycleSum p) :
    curveCohomologyLimitEquiv q p hU (curveCohomologyClassOf q p x) =
      (Q).classOf (sumCurvePush p x) :=
  (S).ext fun i => curveCohomologyStage_class q p hU i x

/-- At the limit, the curve cohomology presentation recovers the full
abelianized fundamental group under the totally imaginary hypothesis. -/
def curveCohomologyReciprocity : (T).inverseLimit ≃ₜ+ B :=
  (curveCohomologyLimitEquiv q p hU).trans (modulusReciprocity q p e hU z)

theorem curveCohomologyReciprocity_classOf (x : CurveCycleSum p) :
    curveCohomologyReciprocity q p e hU z (curveCohomologyClassOf q p x) =
      artin p z (sumCurvePush p x) := by
  rw [curveCohomologyReciprocity, ContinuousAddEquiv.trans_apply,
    curveCohomologyLimitEquiv_classOf, modulusReciprocity_classOf]

theorem curveCohomologyReciprocity_symm_artin (x : CurveCycleSum p) :
    (curveCohomologyReciprocity q p e hU z).symm (artin p z (sumCurvePush p x)) =
      curveCohomologyClassOf q p x := by
  rw [← curveCohomologyReciprocity_classOf q p e hU z, ContinuousAddEquiv.symm_apply_apply]

theorem curveCohomologyReciprocity_symm_henselian (x : HenselianClasses p) :
    (curveCohomologyReciprocity q p e hU z).symm (henselianReciprocity p z x) =
      (curveCohomologyLimitEquiv q p hU).symm ((Q).fromHenselian x) := by
  exact congrArg (curveCohomologyLimitEquiv q p hU).symm
    (modulusReciprocity_symm_henselianReciprocity q p e hU z x)

/-- The same inverse limit obtained from Wiesend classes. -/
def componentCurveCohomologyEquiv :
    (Classes p ⧸ AddSubgroup.connectedComponentOfZero (Classes p)) ≃ₜ+ (T).inverseLimit :=
  (componentModulusEquiv q p e hU z).trans (curveCohomologyLimitEquiv q p hU).symm

theorem componentCurveCohomologyEquiv_mk (x : Classes p) :
    componentCurveCohomologyEquiv q p e hU z (QuotientAddGroup.mk x) =
      (curveCohomologyLimitEquiv q p hU).symm ((Q).fromWiesend x) := by
  rw [componentCurveCohomologyEquiv, ContinuousAddEquiv.trans_apply, componentModulusEquiv_mk]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
