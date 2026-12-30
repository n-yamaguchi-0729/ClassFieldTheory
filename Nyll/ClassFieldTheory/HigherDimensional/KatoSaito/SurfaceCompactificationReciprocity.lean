/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceCompactificationFunctor
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfacePushReciprocity

/-! # Reciprocity and change of compactification of arithmetic surfaces -/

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

variable {F : Type v} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (ι : F →+* U.toScheme.functionField)
    {Ω Ψ : Type u} [Field Ω] [IsSepClosed Ω] [Field Ψ] [IsSepClosed Ψ]
    (z : Spec (.of Ω) ⟶ U.toScheme) (y : Spec (.of Ψ) ⟶ V.toScheme)

local notation "E" => changeCompactification q p hd hU qY pY hdY hV e hA hB ιY
local notation "R" => reciprocity q p hd hU hA ι z
local notation "RY" => reciprocity qY pY hdY hV hB ιY y
local notation "α" => abelianFundamentalGroupHom y e.hom z
local notation "β" => abelianFundamentalGroupHom z e.inv y

/-- Reciprocity is independent of the normal model, with the fundamental
groups compared through the chosen isomorphism of the opens. -/
theorem reciprocity_changeCompactification (a : classGroup V 2) :
    (R) ((E) a) = Additive.ofMul ((α) ((RY) a).toMul) := by
  apply Additive.toMul.injective
  exact (reciprocity_push q p hd hU qY pY hdY hV e.hom hB ιY hA ι z y a).symm

theorem changeCompactification_reciprocity_symm (a : Additive (TopologicalAbelianization π₁ᵉᵗ(y))) :
    (E) ((RY).symm a) = (R).symm (Additive.ofMul ((α) a.toMul)) :=
  push_reciprocity_symm q p hd hU qY pY hdY hV e.hom hB ιY hA ι z y a

theorem reciprocity_changeCompactification_symm (a : classGroup U 2) :
    (RY) ((E).symm a) = Additive.ofMul ((β) ((R) a).toMul) := by
  rw [changeCompactification_symm_apply q p hd hU qY pY hdY hV e hA hB ιY ι]
  apply Additive.toMul.injective
  exact (reciprocity_push qY pY hdY hV q p hd hU e.inv hA ι hB ιY y z a).symm

theorem changeCompactification_symm_reciprocity_symm
    (a : Additive (TopologicalAbelianization π₁ᵉᵗ(z))) :
    (E).symm ((R).symm a) = (RY).symm (Additive.ofMul ((β) a.toMul)) := by
  rw [changeCompactification_symm_apply q p hd hU qY pY hdY hV e hA hB ιY ι]
  exact push_reciprocity_symm qY pY hdY hV q p hd hU e.inv hA ι hB ιY y z a

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
