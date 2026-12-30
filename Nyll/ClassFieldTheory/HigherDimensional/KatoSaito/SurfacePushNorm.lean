/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfacePush
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceNorm

/-! # The cohomological norm is the image of finite pushforward -/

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

local notation "e" => pointDegree q hd hU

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
    (f : V.toScheme ⟶ U.toScheme) [IsFinite f]
    [IsIntegral V.toScheme] [IsDominant pY]
    (hB : HasCommonAffine Y)
    {G : Type w} [Field G] [NumberField G] [NumberField.IsTotallyComplex G]
    (ιY : G →+* V.toScheme.functionField)


local notation "P" => push q p hd hU qY pY hdY hV f hB ιY

/-- All elements of the pushforward image come from Wiesend classes on
the source. This also applies to ramified finite morphisms. -/
theorem push_range :
    (P).toAddMonoidHom.range =
      (Wiesend.Mixed.push pY p f).range.map (wiesend q p hd hU).toAddMonoidHom := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨c, rfl⟩ := (wiesend_quotient qY pY hdY hV).surjective b
    exact ⟨_, ⟨c, rfl⟩, (push_wiesend q p hd hU qY pY hdY hV f hB ιY c).symm⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨_, push_wiesend q p hd hU qY pY hdY hV f hB ιY c⟩

variable [IsFiniteEtale f]

/-- For a finite étale cover of the open the image is the norm group
computed entirely on the base, independently of the compactification upstairs. -/
theorem push_range_eq_normSubgroup :
    (P).toAddMonoidHom.range = normSubgroup q p hd hU (FiniteEtale.mk f) := by
  obtain rfl : pY = f ≫ p := specULiftZIsTerminal.hom_ext _ _
  exact push_range q p hd hU qY (f ≫ p) hdY hV f hB ιY

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
