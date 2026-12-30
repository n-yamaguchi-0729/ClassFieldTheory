/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureResidues

/-! # Individual branch units on the local spectrum

Projection to one branch identifies the local degree-one term with
the units of the residue field at the corresponding height-one prime.
The supported class of the branch is concentrated at that prime. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open Stacks.Chow RingMilnor RingMilnor.Surface MilnorSupport

namespace Branch

/-- The height-one prime of the local ring corresponding to a branch. -/
def prime (q : Branch x) : HeightOnePrime (X.presheaf.stalk x) :=
  (heightOnePrimeEquivCoheightOneGenerization x).symm q

theorem point_prime (q : Branch x) : heightOnePrimeEquivCoheightOneGenerization x q.prime = q :=
  (heightOnePrimeEquivCoheightOneGenerization x).apply_symm_apply q

/-- Transport the residue-field identification along a choice of the branch point. -/
def unitOfPrime (q : Branch x) (p : HeightOnePrime (X.presheaf.stalk x))
    (h : heightOnePrimeEquivCoheightOneGenerization x p = q) :
    K (X.residueField q.val) 1 ≃+ Additive (Kappa p)ˣ := by
  subst q
  exact stalkBranchEquiv x p

theorem unitOfPrime_apply (q : Branch x) (p : HeightOnePrime (X.presheaf.stalk x))
    (h : heightOnePrimeEquivCoheightOneGenerization x p = q) (b : StalkDivisors x) :
    q.unitOfPrime p h (b q) = stalkDivisorEquiv x b p := by
  subst q
  rfl

variable [IsIntegral X] [IsNoetherian X] [IsNormal X]

local notation "M" => absolute (symbolsFunctor 2) X

/-- The codimension-one Milnor local class in the units of the branch field. -/
def unitEquiv (q : Branch x) : PointH (M) q.val 1 ≃+ Additive (Kappa q.prime)ˣ :=
  letI := q.dvr
  (codimOneResidueEquiv q.val 1).trans (q.unitOfPrime q.prime q.point_prime)

theorem unitEquiv_apply (q : Branch x) (b : PointH (M) q.val 1) :
    letI := q.dvr
    q.unitEquiv b = q.unitOfPrime q.prime q.point_prime (codimOneResidueEquiv q.val 1 b) := rfl

end Branch

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] (hd : coheight x = 2)

local notation "M" => absolute (symbolsFunctor 2) X

theorem residueEquiv_prime (q : Branch x) (b : PairGerm (M) x 1) :
    residueEquiv hd b q.prime = q.unitEquiv (component q hd (M) 1 b) := by
  let := q.dvr
  exact (q.unitOfPrime_apply q.prime q.point_prime (divisorEquiv hd b)).symm.trans
    (congrArg (q.unitOfPrime q.prime q.point_prime) (divisorEquiv_apply hd b q))

theorem residueEquiv_includeBranch (q : Branch x) (a : PointH (M) q.val 1) :
    residueEquiv hd (includeBranch hd q (M) 1 a) = single q.prime (q.unitEquiv a) := by
  apply DFinsupp.ext
  intro p
  by_cases e : q.prime = p
  · subst p
    rw [residueEquiv_prime, component_includeBranch, single_apply]
  · have h : heightOnePrimeEquivCoheightOneGenerization x p ≠ q := by
      intro he
      exact e ((heightOnePrimeEquivCoheightOneGenerization x).injective
        (q.point_prime.trans he.symm))
    rw [single_apply_ne e]
    change stalkDivisorEquiv x (divisorEquiv hd (includeBranch hd q (M) 1 a)) p = 0
    rw [stalkDivisorEquiv_apply, divisorEquiv_apply, component_includeBranch_other hd q h,
      map_zero]
    exact map_zero (stalkBranchEquiv x p)

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
