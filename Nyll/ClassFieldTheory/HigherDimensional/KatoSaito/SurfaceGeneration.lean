/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceBranchMoving

/-! # Zero-cycles generate the relative cohomology on an open of a normal arithmetic surface -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

variable {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    (hd : topologicalKrullDim X = 2)

open CategoryTheory.Limits RingMilnor

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    {U : X.Opens} (hU : IsRegular U.toScheme)

local notation "A" => absolute (symbolsFunctor 2) X

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable (I : Modulus U)

open MilnorSupport
open scoped DirectSum

local notation "F" => relativeMilnor I.val 2
local notation "ι" => kernel.ι (reduce (symbolsFunctor 2) I.val)
local notation "e" => pointDegree p hd hU
local notation "Z" c:max => Scheme.IdealSheafData.subscheme (integralComponentAt (Subtype.val c))

local notation "B" => ⨁ c : PointOne X, PointH F c.val 1
local notation "δ" => coniveauDifferential F 1

variable [IsSeparated p] [QuasiCompact p]

/-- Generation by the closed points of the chosen dense open, for every
ideal which is the unit ideal there. -/
theorem interiorCycle_surjective (hu : genericPoint X ∈ U) :
    Function.Surjective (interiorCycle e I) := by
  classical
  apply (interiorCycle_surjective_iff_move (n := 1) hd.le e I).mpr
  intro a
  induction a using DirectSum.induction_on with
  | zero =>
    refine ⟨0, fun z _ => ?_⟩
    rw [map_zero]
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd'⟩ := hb
    refine ⟨c + d, fun z hz => ?_⟩
    rw [map_add, DFinsupp.add_apply, DFinsupp.add_apply, hc z hz, hd' z hz]
  | of x a =>
    by_cases hx : x.val ∈ U
    · refine ⟨0, fun z hz => ?_⟩
      have h : z ≠ x := fun he => hz (he.symm ▸ hx)
      rw [map_zero, DFinsupp.zero_apply, DirectSum.of_eq_of_ne _ _ _ h]
    obtain ⟨b, hb, hb'⟩ := mem_movable p hd I x hu hx a
    refine ⟨b, fun z hz => ?_⟩
    by_cases h : z = x
    · subst z
      rw [DirectSum.of_eq_same]
      exact hb
    rw [DirectSum.of_eq_of_ne _ _ _ h, hb' z h hz]

theorem interiorCycle_surjective_of_isIntegral [IsIntegral U.toScheme] :
    Function.Surjective (interiorCycle e I) := by
  let x : U.toScheme := genericPoint U.toScheme
  exact interiorCycle_surjective p hd hU I ((genericPoint_specializes x.val).mem_open
    U.isOpen x.property)

include p hd hU in
theorem transition_surjective {M : Modulus U} (h : M ≤ I) (hu : genericPoint X ∈ U) :
    Function.Surjective (transition (I := M.val) (J := I.val) h 2) := by
  intro b
  obtain ⟨a, rfl⟩ := interiorCycle_surjective p hd hU I hu b
  exact ⟨interiorCycle (pointDegree p hd hU) M a, transition_interiorCycle _ h a⟩

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
