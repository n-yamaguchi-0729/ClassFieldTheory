/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfacePush

/-! # Functoriality of finite pushforward on arithmetic surfaces -/

@[expose] public section

noncomputable section

universe u v w t

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

open Wiesend.Mixed MilnorSupport

variable {X : Scheme.{u}} {U : X.Opens} [IsIntegral X]
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (hd : topologicalKrullDim X = 2)
    [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    (hU : IsRegular U.toScheme)

open AlgebraicGeometry.FiniteEtale
open scoped HigherDimensionalClassFieldTheory.KatoSaito.ModulusIndex

open Topology ProCGroups.InverseSystems
attribute [local instance] instAddCommGroupAddInverseLimit open_cycle_jacobson

section Identity

variable [IsIntegral U.toScheme] [IsDominant p]
    (hA : HasCommonAffine X)
    {L : Type v} [Field L] [NumberField L] [NumberField.IsTotallyComplex L]
    (ι : L →+* U.toScheme.functionField)

@[simp]
theorem push_id : push q p hd hU q p hd hU (𝟙 U.toScheme) hA ι =
    ContinuousAddMonoidHom.id _ := by
  symm
  apply push_unique
  intro a
  rw [ZeroCycle.push_id, AddMonoidHom.id_apply]
  rfl

end Identity

variable {Y : Scheme.{u}} {V : Y.Opens} [IsIntegral Y]
    (qY : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qY]
    (pY : V.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]
    (hdY : topologicalKrullDim Y = 2)
    [IsNoetherian Y] [IsNormal Y] [JacobsonSpace Y]
    (hV : IsRegular V.toScheme)
    (f : V.toScheme ⟶ U.toScheme) [IsFinite f]
    [IsIntegral V.toScheme] [IsDominant pY]
    (hB : HasCommonAffine Y)
    {G : Type w} [Field G] [NumberField G] [NumberField.IsTotallyComplex G]
    (ιY : G →+* V.toScheme.functionField)

local notation "P" => push q p hd hU qY pY hdY hV f hB ιY

/-- The auxiliary totally complex subfield does not affect pushforward. -/
theorem push_eq {L : Type v} [Field L] [NumberField L] [NumberField.IsTotallyComplex L]
    (ι : L →+* V.toScheme.functionField) :
    (P) = push q p hd hU qY pY hdY hV f hB ι :=
  push_unique q p hd hU qY pY hdY hV f hB ι _ (push_cycle q p hd hU qY pY hdY hV f hB ιY)

variable {Z : Scheme.{u}} {W : Z.Opens} [IsIntegral Z]
    (qZ : Z ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qZ]
    (pZ : W.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pZ] [QuasiCompact pZ] [IsSeparated pZ]
    (hdZ : topologicalKrullDim Z = 2)
    [IsNoetherian Z] [IsNormal Z] [JacobsonSpace Z]
    (hW : IsRegular W.toScheme)
    (g : W.toScheme ⟶ V.toScheme) [IsFinite g]
    [IsIntegral W.toScheme] [IsDominant pZ]
    (hC : HasCommonAffine Z)
    {H : Type t} [Field H] [NumberField H] [NumberField.IsTotallyComplex H]
    (ιZ : H →+* W.toScheme.functionField)

local notation "Q" => push qY pY hdY hV qZ pZ hdZ hW g hC ιZ

/-- Composition of two finite maps of the opens, with arbitrary proper models. -/
theorem push_comp :
    push q p hd hU qZ pZ hdZ hW (g ≫ f) hC ιZ = (P).comp (Q) := by
  symm
  apply push_unique
  intro a
  rw [ContinuousAddMonoidHom.coe_comp, Function.comp_apply, push_cycle, push_cycle,
    ZeroCycle.push_comp, AddMonoidHom.comp_apply]

@[simp]
theorem push_push (a : classGroup W 2) :
    (P) ((Q) a) = push q p hd hU qZ pZ hdZ hW (g ≫ f) hC ιZ a :=
  (DFunLike.congr_fun (push_comp q p hd hU qY pY hdY hV f hB ιY qZ pZ hdZ hW g hC ιZ) a).symm

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
