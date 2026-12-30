/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfacePush

/-! # Reciprocity and pushforward for finite maps of the open surfaces -/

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

local notation "eY" => pointDegree qY hdY hV
local notation "A" => cycleFamily p (interiorCycle e) (transition_interiorCycle e)
  (respectsCurveRelations_interiorCycle q p hd hU)
local notation "B" => cycleFamily pY (interiorCycle eY) (transition_interiorCycle eY)
  (respectsCurveRelations_interiorCycle qY pY hdY hV)
local notation "hc" => cofinal qY pY hdY hV hB ιY
local notation "hs" => fun j =>
  interiorCycle_surjective_of_isIntegral qY hdY hV (OrderDual.ofDual j)

local notation "P" => push q p hd hU qY pY hdY hV f hB ιY

variable [IsIntegral U.toScheme] [IsDominant p]
    (hA : HasCommonAffine X)
    {F : Type v} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (ι : F →+* U.toScheme.functionField)
    {Ω Ψ : Type u} [Field Ω] [IsSepClosed Ω] [Field Ψ] [IsSepClosed Ψ]
    (z : Spec (.of Ω) ⟶ U.toScheme) (y : Spec (.of Ψ) ⟶ V.toScheme)

local notation "R" => reciprocity q p hd hU hA ι z
local notation "RY" => reciprocity qY pY hdY hV hB ιY y
local notation "α" => abelianFundamentalGroupHom y f z

/-- The surface reciprocity isomorphisms intertwine pushforward and
the map of abelianized fundamental groups, for arbitrary base points. -/
theorem reciprocity_push (a : classGroup V 2) :
    (α) ((RY) a).toMul = ((R) ((P) a)).toMul := by
  let φ := abelianFundamentalGroupHom y f z
  have he : (fun b => φ ((RY) b).toMul) = (fun b => ((R) ((P) b)).toMul) := by
    refine (dense_cycle qY pY hdY hV).equalizer (φ.continuous.comp (RY).continuous)
      ((R).continuous.comp (P).continuous) ?_
    funext b
    simp only [Function.comp_apply, reciprocity_cycle, push_cycle]
    exact Wiesend.Mixed.artin_push pY y p z f b
  exact congrFun he a

theorem push_reciprocity_symm (a : Additive (TopologicalAbelianization π₁ᵉᵗ(y))) :
    (P) ((RY).symm a) = (R).symm (Additive.ofMul ((α) a.toMul)) := by
  apply (R).injective
  apply Additive.toMul.injective
  rw [ContinuousAddEquiv.apply_symm_apply,
    ← reciprocity_push q p hd hU qY pY hdY hV f hB ιY hA ι z y,
    ContinuousAddEquiv.apply_symm_apply]
  rfl

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
