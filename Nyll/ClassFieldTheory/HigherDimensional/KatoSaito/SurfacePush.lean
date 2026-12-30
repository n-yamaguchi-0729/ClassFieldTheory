/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceFundamental
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersLimitCofinal

/-! # Finite pushforward for arithmetic surface class groups -/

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

/-- Pushforward uses the finite map on the opens. No extension to a map
of the ambient proper surfaces is necessary. -/
def push : classGroup V 2 →ₜ+ classGroup U 2 :=
  (A).pushOfCofinal (B) f hc (hs)

local notation "P" => push q p hd hU qY pY hdY hV f hB ιY

theorem push_wiesend (a : Wiesend.Mixed.Classes pY) :
    (P) (wiesend qY pY hdY hV a) = wiesend q p hd hU (Wiesend.Mixed.push pY p f a) :=
  (A).pushOfCofinal_fromWiesend (B) f hc (hs) a

theorem push_cycle (a : ZeroCycle V.toScheme) :
    (P) (cycle qY hdY hV a) = cycle q hd hU (ZeroCycle.push f a) := by
  rw [← wiesend_cycles qY pY hdY hV, push_wiesend, Wiesend.Mixed.push_cycles, wiesend_cycles]

theorem push_henselian (a : HenselianClasses pY) :
    (P) (henselian qY pY hdY hV a) = henselian q p hd hU (henselianPush pY p f a) :=
  (A).pushOfCofinal_fromHenselian (B) f hc (hs) a

theorem push_unique (L : classGroup V 2 →ₜ+ classGroup U 2)
    (hL : ∀ a, L (cycle qY hdY hV a) = cycle q hd hU (ZeroCycle.push f a)) : L = (P) :=
  by
    apply DFunLike.coe_injective
    apply (dense_cycle qY pY hdY hV).equalizer L.continuous (P).continuous
    funext a
    exact (hL a).trans (push_cycle q p hd hU qY pY hdY hV f hB ιY a).symm

include p pY hB ιY in
theorem exists_push_stage (I : Modulus U) :
    ∃ J : Modulus V, (interiorCycle eY J).ker ≤
      ((interiorCycle e I).comp (ZeroCycle.push f)).ker := by
  obtain ⟨j, hj⟩ := (A).exists_push_stage (B) f hc (OrderDual.toDual I)
  exact ⟨OrderDual.ofDual j, hj⟩

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
