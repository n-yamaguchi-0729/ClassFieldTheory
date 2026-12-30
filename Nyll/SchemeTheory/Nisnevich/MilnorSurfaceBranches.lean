/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceApproximation
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceCongruence
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceSupportSplit

/-! # The algebraic presentation on branches outside a modulus

Take rational functions on all prime divisors not contained in the
support. Impose the tame-residue relations of precisely those classes
satisfying the local Milnor congruences at the omitted primes.
-/

@[expose] public section

noncomputable section

universe u

open Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
open scoped DirectSum

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] (J : Ideal R)

/-- The prime divisors contained in the boundary. -/
def boundaryPrimes : Set (HeightOnePrime R) := {p | J ≤ p.val.asIdeal}

/-- A prime divisor not contained in the boundary. -/
abbrev InteriorPrime := {p : HeightOnePrime R // ¬ J ≤ p.val.asIdeal}

/-- The direct sum of the rational functions on the interior prime divisors. -/
abbrev BranchTerms := ⨁ p : InteriorPrime J, Additive (Kappa p.val)ˣ

/-- Forget the functions along the boundary components. -/
def restrictResidues : Residues R →+ BranchTerms J :=
  restrictSum (fun p : HeightOnePrime R => Additive (Kappa p)ˣ) (fun p => ¬ J ≤ p.val.asIdeal)

@[simp]
theorem restrictResidues_apply (b : Residues R) (p : InteriorPrime J) :
    restrictResidues J b p = b p.val := rfl

/-- Include one interior branch in the family of functions. -/
def putBranch (p : InteriorPrime J) : Additive (Kappa p.val)ˣ →+ BranchTerms J :=
  (restrictResidues J).comp (single p.val)

@[simp]
theorem putBranch_apply (p : InteriorPrime J) (z : Additive (Kappa p.val)ˣ) :
    putBranch J p z p = z := single_apply _ _

theorem putBranch_apply_ne {p q : InteriorPrime J} (h : p ≠ q)
    (z : Additive (Kappa p.val)ˣ) : putBranch J p z q = 0 :=
  single_apply_ne (Subtype.val_injective.ne h) _

theorem putBranch_eq_of [DecidableEq (InteriorPrime J)] (p : InteriorPrime J)
    (z : Additive (Kappa p.val)ˣ) :
    putBranch J p z = DirectSum.of (fun q : InteriorPrime J => Additive (Kappa q.val)ˣ) p z := by
  apply DirectSum.ext
  intro q
  by_cases h : p = q
  · subst q
    rw [putBranch_apply, DirectSum.of_eq_same]
  · rw [putBranch_apply_ne J h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]

variable [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

local notation "F" => FractionRing R

/-- The Milnor congruence homomorphism with the induced local ideals. -/
def modulusMap (d : ℕ) :=
  boundaryMap (boundaryPrimes J) (fun p => J.map (algebraMap R (At p.val))) d

omit [IsNoetherianRing R] [IsIntegrallyClosed R] in
theorem mem_modulusMap_ker_iff {d : ℕ} (a : K F d) :
    a ∈ (modulusMap J d).ker ↔ ∀ p : HeightOnePrime R, J ≤ p.val.asIdeal →
      a ∈ fractionCongruence F (J.map (algebraMap R (At p))) d := by
  rw [modulusMap, mem_boundaryMap_ker_iff]
  exact ⟨fun h p hp => h ⟨p, hp⟩, fun h p => h _ p.property⟩

/-- Relations of admissible Milnor classes in degree two. -/
def branchRelations : AddSubgroup (BranchTerms J) :=
  (modulusMap J 2).ker.map ((restrictResidues J).comp (residues R))

theorem mem_branchRelations_iff (b : BranchTerms J) :
    b ∈ branchRelations J ↔
      ∃ a : K F 2, a ∈ (modulusMap J 2).ker ∧ restrictResidues J (residues R a) = b := Iff.rfl

variable [UniqueFactorizationMonoid R] [IsLocalRing R]

/-- A function congruent to one on one branch gives a relation on its own. -/
theorem putBranch_mem_relations (p : InteriorPrime J) {a : Additive (Kappa p.val)ˣ}
    (ha : a ∈ branchPrincipal J p.val) : putBranch J p a ∈ branchRelations J := by
  obtain ⟨z, hz, hm⟩ := exists_single_of_branchPrincipal J p.val ha
  refine (mem_branchRelations_iff J _).mpr ⟨z, (mem_modulusMap_ker_iff J z).mpr ?_, ?_⟩
  · intro q hq
    exact hm q (fun h => p.property (h ▸ hq))
  · rw [hz]
    rfl

end AlgebraicGeometry.RingMilnor.Surface
