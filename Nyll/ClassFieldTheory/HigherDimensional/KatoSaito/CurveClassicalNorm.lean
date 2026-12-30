/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveChow
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveRayNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClassicalNormQuotient

/-! # Classical norms and the Nisnevich class group of an open curve -/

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

open FunctionField.RayClass

variable [IsDominant f]

theorem push_ideleClass :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField b).toAlgebra
    let _ := curveFunctionField c
    let _ := curveFunctionField b
    ∀ a : FunctionField.IdeleClassGroup k L,
      push d j e i f h (ideleClass d j a).toAdd =
        (ideleClass e i (curveFieldNorm c b f h a)).toAdd := by
  intro src tgt cv dv a
  rw [ideleClass_wiesend, push_wiesendEquiv, mapClasses_fromIdeleClass, ideleClass_wiesend]

variable [IsFinite f]

omit [IsDominant f] in
theorem wiesendEquiv_norm :
    (Wiesend.push c b f h).range.map (wiesendEquiv e i).toAddMonoidHom =
      (push d j e i f h).toAddMonoidHom.range := by
  ext a
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, push_wiesendNorm d j e i f h x⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (wiesendEquiv d j).surjective x
    exact ⟨_, ⟨y, rfl⟩, (push_wiesendNorm d j e i f h y).symm⟩

/-- Passage to the norm quotient on the two presentations. -/
def wiesendNormEquiv :
    (Wiesend.Classes b ⧸ (Wiesend.push c b f h).range) ≃+
      (classGroup U 1 ⧸ (push d j e i f h).toAddMonoidHom.range) :=
  QuotientAddGroup.congr _ _ (wiesendEquiv e i).toAddEquiv (wiesendEquiv_norm d j e i f h)

/-- Change presentations in either direction on the actual norm
quotient. No conductor bound or abelian hypothesis is necessary. -/
def classicalNormEquiv :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField b).toAlgebra
    let _ := curveFunctionField c
    let _ := curveFunctionField b
    let _ := FunctionField.IdeleClassGroup.commGroup k K
    (FunctionField.IdeleClassGroup k K ⧸
      ((curveFieldNorm c b f h).range ⊔ interiorUnitClasses (closedPointPlace b))) ≃*
        Multiplicative (classGroup U 1 ⧸ (push d j e i f h).toAddMonoidHom.range) := by
  intro src tgt cv dv comm
  exact (Wiesend.classicalNormEquiv c b f h).trans
    (wiesendNormEquiv d j e i f h).toMultiplicative

@[simp]
theorem classicalNormEquiv_mk :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField b).toAlgebra
    let _ := curveFunctionField c
    let _ := curveFunctionField b
    let _ := FunctionField.IdeleClassGroup.commGroup k K
    ∀ a : FunctionField.IdeleClassGroup k K,
      (classicalNormEquiv d j e i f h (QuotientGroup.mk a)).toAdd =
        QuotientAddGroup.mk (ideleClass e i a).toAdd := by
  intro src tgt cv dv comm a
  rw [ideleClass_wiesend]
  rfl

theorem classicalNormEquiv_symm_mk :
    let _ : Algebra k L := (baseToFunctionField c).toAlgebra
    let _ : Algebra k K := (baseToFunctionField b).toAlgebra
    let _ := curveFunctionField c
    let _ := curveFunctionField b
    let _ := FunctionField.IdeleClassGroup.commGroup k K
    ∀ a : FunctionField.IdeleClassGroup k K,
      (classicalNormEquiv d j e i f h).symm
        (Multiplicative.ofAdd (QuotientAddGroup.mk (ideleClass e i a).toAdd)) =
          QuotientGroup.mk a := by
  intro src tgt cv dv comm a
  rw [← classicalNormEquiv_mk d j e i f h]
  exact (classicalNormEquiv d j e i f h).symm_apply_apply (QuotientGroup.mk a)

end HigherDimensionalClassFieldTheory.KatoSaito.Curve
