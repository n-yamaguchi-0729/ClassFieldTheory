/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModulusTests
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveCohomologyReciprocity

/-! # Zero cycles and closed points in the curve cohomology presentation

No choice of curves through the points of a zero cycle is required.
At a common modulus the class is computed by the inverse of the
corresponding stage isomorphism.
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

open scoped HigherDimensionalClassFieldTheory.KatoSaito.ModulusIndex

variable [IsIntegral U.toScheme] [IsDominant p]
    {F : Type v} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (e : F →+* U.toScheme.functionField) (hU : IsRegular U.toScheme)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ U.toScheme)

local notation "Q" => modulusFamily q p
local notation "S" => modulusSystem q p
local notation "seq" => arithmeticSequence_of_dominant p hU z
local notation "B" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))

local notation "T" => curveCohomologySystem q p
local notation "E" => curveCohomologyLimitEquiv q p hU
local notation "r" => modulusReciprocity q p e hU z
local notation "c" => curveCohomologyReciprocity q p e hU z

/-- The class of a zero cycle in the inverse limit obtained from
first cohomology of curves with congruence conditions. -/
def curveCohomologyCycle : ZeroCycle U.toScheme →+ (T).inverseLimit :=
  (E).symm.toAddEquiv.toAddMonoidHom.comp (Q).classOf

local notation "γ" => curveCohomologyCycle q p hU

@[simp]
theorem curveCohomologyLimitEquiv_cycle (a : ZeroCycle U.toScheme) :
    (E) ((γ) a) = (Q).classOf a :=
  (E).apply_symm_apply _

theorem curveCohomologyCycle_sumCurvePush (a : CurveCycleSum p) :
    (γ) (sumCurvePush p a) = curveCohomologyClassOf q p a := by
  apply (E).injective
  rw [curveCohomologyLimitEquiv_cycle, curveCohomologyLimitEquiv_classOf]

theorem projection_curveCohomologyCycle (i : (Modulus U)ᵒᵈ) (a : ZeroCycle U.toScheme) :
    (T).projection i ((γ) a) = (curveCohomologyStage q p hU i).symm ((Q).map i a) :=
  projection_curveCohomologyLimitEquiv_symm q p hU i ((Q).classOf a)

theorem curveCohomologyCycle_eq_iff (a b : ZeroCycle U.toScheme) :
    (γ) a = (γ) b ↔ ∀ I : Modulus U, a - b ∈ modulusRelations q p I := by
  rw [← (E).injective.eq_iff, curveCohomologyLimitEquiv_cycle,
    curveCohomologyLimitEquiv_cycle, modulusClass_eq_iff]

@[simp]
theorem curveCohomologyReciprocity_cycle (a : ZeroCycle U.toScheme) :
    (c) ((γ) a) = artin p z a := by
  rw [curveCohomologyReciprocity, ContinuousAddEquiv.trans_apply,
    curveCohomologyLimitEquiv_cycle, modulusReciprocity_classOf]

@[simp]
theorem curveCohomologyReciprocity_symm_cycle (a : ZeroCycle U.toScheme) :
    (c).symm (artin p z a) = (γ) a :=
  (c).symm_apply_eq.mpr (curveCohomologyReciprocity_cycle q p e hU z a).symm

theorem curveCohomologyReciprocity_point (x : closedPoints U.toScheme) :
    let := p.arithmetic_finite_residueField x
    (c) ((γ) (ZeroCycle.point x)) = Additive.ofMul (closedPointFrobenius z x) :=
  (curveCohomologyReciprocity_cycle q p e hU z _).trans (artin_point p z x)

theorem curveCohomologyReciprocity_symm_frobenius (x : closedPoints U.toScheme) :
    let := p.arithmetic_finite_residueField x
    (c).symm (Additive.ofMul (closedPointFrobenius z x)) = (γ) (ZeroCycle.point x) := by
  intro
  exact (c).symm_apply_eq.mpr (curveCohomologyReciprocity_point q p e hU z x).symm

theorem modulusReciprocity_point (x : closedPoints U.toScheme) :
    let := p.arithmetic_finite_residueField x
    (r) ((Q).classOf (ZeroCycle.point x)) = Additive.ofMul (closedPointFrobenius z x) :=
  (modulusReciprocity_classOf q p e hU z _).trans (artin_point p z x)

theorem modulusReciprocity_symm_frobenius (x : closedPoints U.toScheme) :
    let := p.arithmetic_finite_residueField x
    (r).symm (Additive.ofMul (closedPointFrobenius z x)) =
      (Q).classOf (ZeroCycle.point x) := by
  intro
  exact (r).symm_apply_eq.mpr (modulusReciprocity_point q p e hU z x).symm

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
