/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceFundamental
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersChange

/-! # From relative surface cohomology to curve congruences at a single modulus -/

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

open Topology ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable [IsIntegral U.toScheme] [IsDominant p]
    (hA : MilnorSupport.HasCommonAffine X)

variable (I : Modulus U) (hI : I.val.support = U.compl)

local notation "S" => modulusSystem q p
local notation "Q" => modulusFamily q p
local notation "i" => OrderDual.toDual I
local notation "f" => interiorCycle e I
local notation "hs" => interiorCycle_surjective_of_isIntegral q hd hU I

include hI hA in
theorem ker_le_stage : (f).ker ≤ ((Q).map (i)).ker := by
  rw [modulusFamily_ker]
  exact interiorCycle_ker_le_modulusRelations q p hd hU I hI hA

/-- At a modulus supported on the entire boundary the cycle map admits
a canonical quotient, with no extension of the ground field. -/
def toModulus : KatoSaito.Classes I.val 2 →+ (S).X (i) :=
  (f).liftOfSurjective (hs)
    ⟨(Q).map (i), ker_le_stage q p hd hU hA I hI⟩

local notation "π" => toModulus q p hd hU hA I hI

theorem toModulus_cycle (a : ZeroCycle U.toScheme) :
    (π) ((f) a) = (Q).map (i) a :=
  (f).liftOfRightInverse_comp_apply _ _
    ⟨(Q).map (i), ker_le_stage q p hd hU hA I hI⟩ a

theorem toModulus_surjective : Function.Surjective (π) := by
  intro b
  obtain ⟨a, rfl⟩ := modulusFamily_surjective q p (i) b
  exact ⟨(f) a, toModulus_cycle q p hd hU hA I hI a⟩

theorem toModulus_transition (J : Modulus U) (hJ : J.val.support = U.compl)
    (h : I ≤ J) (a : KatoSaito.Classes I.val 2) :
    toModulus q p hd hU hA J hJ (transition (I := I.val) (J := J.val) h 2 a) =
      modulusTransition q p h ((π) a) := by
  obtain ⟨b, rfl⟩ := (hs) a
  rw [transition_interiorCycle, toModulus_cycle, toModulus_cycle, modulusTransition_cycle]

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
