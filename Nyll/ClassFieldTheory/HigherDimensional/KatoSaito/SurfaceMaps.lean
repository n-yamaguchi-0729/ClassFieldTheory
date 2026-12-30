/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceGeneration
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ComparisonCriterion

/-! # From Wiesend classes and henselian idèles to relative Milnor cohomology -/

@[expose] public section

noncomputable section

universe u v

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

local notation "g" => interiorCycle e
local notation "ht" => transition_interiorCycle e
local notation "hr" => respectsCurveRelations_interiorCycle q p hd hU

/-- Zero-cycle classes on the dense open, simultaneously at all moduli. -/
def cycle : ZeroCycle U.toScheme →+ classGroup U 2 :=
  interiorCycleLimit e

theorem projection_cycle (I : Modulus U) (a : ZeroCycle U.toScheme) :
    projection U 2 I (cycle q hd hU a) = g I a :=
  projection_interiorCycleLimit e I a

/-- Continuous extension of the surface cycle map to Wiesend classes. -/
def wiesend : Wiesend.Mixed.Classes p →ₜ+ classGroup U 2 :=
  fromWiesend p g ht hr

/-- The corresponding map defined using henselian local fields. -/
def henselian : HenselianClasses p →ₜ+ classGroup U 2 :=
  fromHenselian p g ht hr

theorem henselian_apply (a : HenselianClasses p) :
    henselian q p hd hU a = wiesend q p hd hU (henselianInclusion p a) := rfl

theorem wiesend_cycles (a : ZeroCycle U.toScheme) :
    wiesend q p hd hU (cycles p a) = cycle q hd hU a := by
  apply classGroup_ext
  intro I
  rw [projection_cycle]
  exact projection_fromWiesend_cycles p g ht hr I a

theorem henselian_cycles (a : ZeroCycle U.toScheme) :
    henselian q p hd hU (henselianCycles p a) = cycle q hd hU a := by
  apply classGroup_ext
  intro I
  rw [projection_cycle]
  exact projection_fromHenselian_cycles p g ht hr I a

variable [IsIntegral U.toScheme] [IsDominant p]

local notation "hs" => fun I => interiorCycle_surjective_of_isIntegral q hd hU I

include q p hd hU in
/-- Finiteness at every modulus. No hypothesis on the field of constants is needed. -/
theorem finite_classes (I : Modulus U) : Finite (KatoSaito.Classes I.val 2) :=
  finite_of_cycleMap p g hr (hs) hU I

include q p hd hU in
theorem compact_classGroup : CompactSpace (classGroup U 2) :=
  compact_of_cycleMaps p g hr (hs) hU

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
