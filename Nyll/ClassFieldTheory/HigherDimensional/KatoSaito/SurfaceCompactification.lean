/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfacePushFunctor

import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceOpenCongruence

/-! # Independence of the normal compactification for arithmetic surfaces

An isomorphism of the regular opens suffices. The two compactifications
need not be comparable. The inverse is the finite pushforward along
the inverse open isomorphism.
-/

@[expose] public section

noncomputable section

universe u v w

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

local notation "P" => push q p hd hU qY pY hdY hV e.hom hB ιY
local notation "ιX" => RingHom.comp (RingEquiv.toRingHom (Puncture.openFieldEquiv e.inv)) ιY
local notation "Q" => push qY pY hdY hV q p hd hU e.inv hA (ιX)

/-- Transport Kato–Saito classes by an isomorphism of the open schemes.
The totally complex subfield is required on just one side. -/
def changeCompactification : classGroup V 2 ≃ₜ+ classGroup U 2 where
  toFun := (P)
  invFun := (Q)
  left_inv _ := by
    simp only [push_push, Iso.hom_inv_id, push_id]
    rfl
  right_inv _ := by
    simp only [push_push, Iso.inv_hom_id, push_id]
    rfl
  map_add' := map_add (P)
  continuous_toFun := (P).continuous
  continuous_invFun := (Q).continuous

local notation "E" => changeCompactification q p hd hU qY pY hdY hV e hA hB ιY

theorem changeCompactification_apply (a : classGroup V 2) : (E) a = (P) a := rfl

/-- The inverse works with any totally complex field of constants on the target. -/
theorem changeCompactification_symm_apply
    {L : Type v} [Field L] [NumberField L] [NumberField.IsTotallyComplex L]
    (ι : L →+* U.toScheme.functionField) (a : classGroup U 2) :
    (E).symm a = push qY pY hdY hV q p hd hU e.inv hA ι a :=
  DFunLike.congr_fun (push_eq qY pY hdY hV q p hd hU e.inv hA (ιX) ι) a

@[simp]
theorem changeCompactification_cycle (a : ZeroCycle V.toScheme) :
    (E) (cycle qY hdY hV a) = cycle q hd hU (ZeroCycle.push e.hom a) :=
  push_cycle q p hd hU qY pY hdY hV e.hom hB ιY a

@[simp]
theorem changeCompactification_symm_cycle (a : ZeroCycle U.toScheme) :
    (E).symm (cycle q hd hU a) = cycle qY hdY hV (ZeroCycle.push e.inv a) :=
  push_cycle qY pY hdY hV q p hd hU e.inv hA (ιX) a

@[simp high]
theorem changeCompactification_point (a : closedPoints V.toScheme) :
    (E) (cycle qY hdY hV (ZeroCycle.point a)) =
      cycle q hd hU (ZeroCycle.point (e.hom.onClosedPoints a)) := by
  rw [changeCompactification_cycle, ZeroCycle.push_point,
    residueDegree_eq_one_of_isPreimmersion, one_smul]

@[simp high]
theorem changeCompactification_symm_point (a : closedPoints U.toScheme) :
    (E).symm (cycle q hd hU (ZeroCycle.point a)) =
      cycle qY hdY hV (ZeroCycle.point (e.inv.onClosedPoints a)) := by
  rw [changeCompactification_symm_cycle, ZeroCycle.push_point,
    residueDegree_eq_one_of_isPreimmersion, one_smul]

@[simp]
theorem changeCompactification_wiesend (a : Wiesend.Mixed.Classes pY) :
    (E) (wiesend qY pY hdY hV a) = wiesend q p hd hU (Wiesend.Mixed.push pY p e.hom a) :=
  push_wiesend q p hd hU qY pY hdY hV e.hom hB ιY a

@[simp]
theorem changeCompactification_symm_wiesend (a : Wiesend.Mixed.Classes p) :
    (E).symm (wiesend q p hd hU a) = wiesend qY pY hdY hV (Wiesend.Mixed.push p pY e.inv a) :=
  push_wiesend qY pY hdY hV q p hd hU e.inv hA (ιX) a

@[simp]
theorem changeCompactification_henselian (a : HenselianClasses pY) :
    (E) (henselian qY pY hdY hV a) = henselian q p hd hU (henselianPush pY p e.hom a) :=
  push_henselian q p hd hU qY pY hdY hV e.hom hB ιY a

@[simp]
theorem changeCompactification_symm_henselian (a : HenselianClasses p) :
    (E).symm (henselian q p hd hU a) = henselian qY pY hdY hV (henselianPush p pY e.inv a) :=
  push_henselian qY pY hdY hV q p hd hU e.inv hA (ιX) a

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
