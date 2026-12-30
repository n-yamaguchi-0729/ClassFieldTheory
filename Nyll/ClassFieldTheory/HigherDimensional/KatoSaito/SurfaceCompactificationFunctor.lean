/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceCompactification

/-! # Functoriality of change of compactification -/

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
theorem changeCompactification_refl :
    changeCompactification q p hd hU q p hd hU (Iso.refl U.toScheme) hA hA ι =
      ContinuousAddEquiv.refl _ := by
  apply DFunLike.ext
  intro a
  exact DFunLike.congr_fun (push_id q p hd hU hA ι) a

end Identity

variable {Y : Scheme.{u}} {V : Y.Opens} [IsIntegral Y]
    (qY : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qY]
    (pY : V.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]
    (hdY : topologicalKrullDim Y = 2)
    [IsNoetherian Y] [IsNormal Y] [JacobsonSpace Y]
    (hV : IsRegular V.toScheme)
    (e : V.toScheme ≅ U.toScheme)
    [IsIntegral U.toScheme] [IsDominant p]
    [IsIntegral V.toScheme] [IsDominant pY]
    (hA : HasCommonAffine X) (hB : HasCommonAffine Y)
    {G : Type w} [Field G] [NumberField G] [NumberField.IsTotallyComplex G]
    (ιY : G →+* V.toScheme.functionField)

local notation "E" => changeCompactification q p hd hU qY pY hdY hV e hA hB ιY

theorem changeCompactification_eq
    {L : Type v} [Field L] [NumberField L] [NumberField.IsTotallyComplex L]
    (ι : L →+* V.toScheme.functionField) :
    (E) = changeCompactification q p hd hU qY pY hdY hV e hA hB ι := by
  apply DFunLike.ext
  intro a
  exact DFunLike.congr_fun (push_eq q p hd hU qY pY hdY hV e.hom hB ιY ι) a

/-- Transport back using any allowed field of constants on the other open. -/
theorem changeCompactification_symm
    {L : Type v} [Field L] [NumberField L] [NumberField.IsTotallyComplex L]
    (ι : L →+* U.toScheme.functionField) :
    (E).symm = changeCompactification qY pY hdY hV q p hd hU e.symm hB hA ι := by
  apply DFunLike.ext
  intro a
  exact changeCompactification_symm_apply q p hd hU qY pY hdY hV e hA hB ιY ι a

variable {Z : Scheme.{u}} {W : Z.Opens} [IsIntegral Z]
    (qZ : Z ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qZ]
    (pZ : W.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pZ] [QuasiCompact pZ] [IsSeparated pZ]
    (hdZ : topologicalKrullDim Z = 2)
    [IsNoetherian Z] [IsNormal Z] [JacobsonSpace Z]
    (hW : IsRegular W.toScheme)
    [IsIntegral W.toScheme] [IsDominant pZ]
    (hC : HasCommonAffine Z)
    {H : Type t} [Field H] [NumberField H] [NumberField.IsTotallyComplex H]
    (ιZ : H →+* W.toScheme.functionField)

variable (k : W.toScheme ≅ V.toScheme)

local notation "D" => changeCompactification qY pY hdY hV qZ pZ hdZ hW k hB hC ιZ
local notation "C" => changeCompactification q p hd hU qZ pZ hdZ hW (k ≪≫ e) hA hC ιZ

/-- Consecutive changes give the transport for the composite isomorphism. -/
@[simp]
theorem changeCompactification_trans : (D).trans (E) = (C) := by
  apply DFunLike.ext
  intro a
  exact push_push q p hd hU qY pY hdY hV e.hom hB ιY qZ pZ hdZ hW k.hom hC ιZ a

@[simp]
theorem changeCompactification_changeCompactification (a : classGroup W 2) :
    (E) ((D) a) = (C) a :=
  DFunLike.congr_fun
    (changeCompactification_trans q p hd hU qY pY hdY hV e hA hB ιY qZ pZ hdZ hW hC ιZ k) a

/-- Change the target compactification of a pushforward. -/
@[simp]
theorem changeCompactification_push (g : W.toScheme ⟶ V.toScheme) [IsFinite g]
    (a : classGroup W 2) :
    (E) (push qY pY hdY hV qZ pZ hdZ hW g hC ιZ a) =
      push q p hd hU qZ pZ hdZ hW (g ≫ e.hom) hC ιZ a :=
  push_push q p hd hU qY pY hdY hV e.hom hB ιY qZ pZ hdZ hW g hC ιZ a

omit [IsDominant p] [IsIntegral U.toScheme] in
/-- Change the source compactification of a pushforward. -/
@[simp]
theorem push_changeCompactification (f : V.toScheme ⟶ U.toScheme) [IsFinite f]
    (a : classGroup W 2) :
    push q p hd hU qY pY hdY hV f hB ιY ((D) a) =
      push q p hd hU qZ pZ hdZ hW (k.hom ≫ f) hC ιZ a :=
  push_push q p hd hU qY pY hdY hV f hB ιY qZ pZ hdZ hW k.hom hC ιZ a

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
