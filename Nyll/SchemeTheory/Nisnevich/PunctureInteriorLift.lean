/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureInterior

/-! # Lifting rational functions on the interior branches

The direct sum of the interior residue groups is the subgroup of
the supported germ with zero boundary-divisor components. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open scoped DirectSum
open Stacks.Chow RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] IsNormal.stalk_normal

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] (hd : coheight x = 2)
    (I : X.IdealSheafData)

local notation "M" => absolute (symbolsFunctor 2) X
local notation "N" => relative (symbolsFunctor 2) I
local notation "ι" => kernel.ι (reduce (symbolsFunctor 2) I)
local notation "η" => genericPoint X
local notation "R" => X.presheaf.stalk x
local notation "J" => I.stalkIdeal x

/-- Include the term for one prime outside the boundary. -/
def interiorAt (p : InteriorPrime (J)) :
    Additive (Kappa p.val)ˣ →+ PairGerm (N) x 1 :=
  (includeBranch hd (heightOnePrimeEquivCoheightOneGenerization x p.val) (N) 1).comp
    (interiorCoordinate I p).symm.toAddMonoidHom

theorem interiorValue_interiorAt (p : InteriorPrime (J)) (a : Additive (Kappa p.val)ˣ) :
    interiorValue hd I (interiorAt hd I p a) = putBranch (J) p a := by
  apply DFinsupp.ext
  intro q
  rw [interiorValue_apply]
  by_cases e : p = q
  · subst q
    rw [putBranch_apply]
    exact (congrArg (interiorCoordinate I p)
      (component_includeBranch hd (heightOnePrimeEquivCoheightOneGenerization x p.val)
        ((interiorCoordinate I p).symm a))).trans ((interiorCoordinate I p).apply_symm_apply a)
  · have h := (heightOnePrimeEquivCoheightOneGenerization x).injective.ne
      (Subtype.val_injective.ne (Ne.symm e))
    rw [putBranch_apply_ne _ e]
    exact (congrArg (interiorCoordinate I q)
      (component_includeBranch_other hd _ h ((interiorCoordinate I p).symm a))).trans
      (map_zero _)

theorem noBoundary_interiorAt (p : InteriorPrime (J)) (a : Additive (Kappa p.val)ˣ) :
    NoBoundary hd I (interiorAt hd I p a) := by
  intro q h
  have e : q ≠ heightOnePrimeEquivCoheightOneGenerization x p.val := by
    rintro rfl
    exact p.property ((mem_support_iff I x p.val).mp h)
  exact component_includeBranch_other hd _ e ((interiorCoordinate I p).symm a)

/-- Lift a family of interior functions to a supported germ with zero boundary terms. -/
def interiorLift : BranchTerms (J) →+ PairGerm (N) x 1 := by
  classical
  exact DirectSum.toAddMonoid (interiorAt hd I)

theorem interiorLift_putBranch (p : InteriorPrime (J)) (a : Additive (Kappa p.val)ˣ) :
    interiorLift hd I (putBranch (J) p a) = interiorAt hd I p a := by
  classical
  rw [putBranch_eq_of, interiorLift, DirectSum.toAddMonoid_of]

theorem interiorValue_interiorLift (b : BranchTerms (J)) :
    interiorValue hd I (interiorLift hd I b) = b := by
  classical
  induction b using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of p a => rw [← putBranch_eq_of _, interiorLift_putBranch, interiorValue_interiorAt]
  | add b c hb hc => rw [map_add, map_add, hb, hc]

theorem noBoundary_interiorLift (b : BranchTerms (J)) :
    NoBoundary hd I (interiorLift hd I b) := by
  classical
  intro q h
  induction b using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of p a =>
    rw [← putBranch_eq_of _, interiorLift_putBranch]
    exact noBoundary_interiorAt hd I p a q h
  | add b c hb hc => rw [map_add, map_add, hb, hc, add_zero]

theorem interiorLift_interiorValue (b : PairGerm (N) x 1) (h : NoBoundary hd I b) :
    interiorLift hd I (interiorValue hd I b) = b :=
  eq_of_interiorValue hd I (noBoundary_interiorLift hd I _) h (interiorValue_interiorLift hd I _)

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
