/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBranches

/-! # Moving branch representatives away from any finite set

Apply simultaneous approximation to the union of the boundary and the
excluded prime divisors. On the boundary impose the original Milnor
congruence. At all excluded divisors prescribe the tame residue. This
argument works on a normal Noetherian domain, with arbitrary residue fields.
-/

@[expose] public section

noncomputable section

universe u

open Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] (J : Ideal R)

local notation "F" => FractionRing R

theorem boundaryPrimes_finite (hJ : J ≠ ⊥) : (boundaryPrimes J).Finite := by
  obtain ⟨a, ha, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  exact (finite_heightOnePrime_mem (mem_nonZeroDivisors_of_ne_zero hn)).subset
    (fun _ h => h ha)

omit [IsNoetherianRing R] in
theorem branchLocalization_ne_bot (hJ : J ≠ ⊥) (p : HeightOnePrime R) :
    J.map (algebraMap R (At p)) ≠ ⊥ :=
  (Ideal.map_eq_bot_iff_of_injective (IsLocalization.injective (At p)
    p.val.asIdeal.primeCompl_le_nonZeroDivisors)).not.mpr hJ

variable [IsIntegrallyClosed R]

attribute [local instance] dvr

theorem residueAt_surjective (p : HeightOnePrime R) : Function.Surjective (residueAt p) :=
  (unitsEquiv (Kappa p)).surjective.comp (tameResidue_surjective (At p) F 1)

theorem residueAt_eq_zero_of_mem (p : HeightOnePrime R) (I : Ideal (At p)) {z : K F 2}
    (hz : z ∈ fractionCongruence F I 2) : residueAt p z = 0 := by
  obtain ⟨a, _, rfl⟩ := hz
  have h : RingMilnor.map (algebraMap (At p) F) 2 a ∈ (tameResidue (At p) F 1).ker := by
    rw [tameResidue_ker]
    exact ⟨a, rfl⟩
  rw [AddMonoidHom.mem_ker] at h
  rw [residueAt, AddMonoidHom.comp_apply, h, map_zero]

variable {S : Set (InteriorPrime J)} (hS : S.Finite)

include hS in
theorem exists_admissible_approximation (n : ℕ) (a : InteriorPrime J → K F (n + 1)) :
    ∃ z ∈ (modulusMap J (n + 1)).ker, ∀ p ∈ S,
      z - a p ∈ fractionCongruence F (J.map (algebraMap R (At p.val))) (n + 1) := by
  classical
  by_cases hJ : J = ⊥
  · exact ⟨0, AddSubgroup.zero_mem _, fun p => (p.property (hJ.le.trans bot_le)).elim⟩
  let B := boundaryPrimes J ∪ Subtype.val '' S
  let : Finite B := ((boundaryPrimes_finite J hJ).union (hS.image Subtype.val)).to_subtype
  let I : ∀ p : B, Ideal (At p.val) := fun p => J.map (algebraMap R (At p.val))
  let b (p : B) := if h : ¬ J ≤ p.val.val.asIdeal then a ⟨p.val, h⟩ else 0
  obtain ⟨z, hz⟩ := boundaryMap_surjective B I (fun p => branchLocalization_ne_bot J hJ p.val)
    n (fun p => QuotientAddGroup.mk (b p))
  have he (p : B) : z - b p ∈ fractionCongruence F (I p) (n + 1) :=
    QuotientAddGroup.eq_iff_sub_mem.mp (congrFun hz p)
  refine ⟨z, (mem_modulusMap_ker_iff J z).mpr ?_, ?_⟩
  · intro p hp
    have h := he ⟨p, Or.inl hp⟩
    rw [show b ⟨p, Or.inl hp⟩ = 0 from dite_eq_right (not_not.mpr hp), sub_zero] at h
    exact h
  · intro p hp
    let q : B := ⟨p.val, Or.inr ⟨p, hp, rfl⟩⟩
    have h := he q
    rw [show b q = a p from dite_eq_left p.property] at h
    exact h

include hS in
/-- An admissible K₂ relation with prescribed residues at the excluded primes. -/
theorem exists_admissible_residues (a : ∀ p : InteriorPrime J, Additive (Kappa p.val)ˣ) :
    ∃ z ∈ (modulusMap J 2).ker, ∀ p ∈ S, residueAt p.val z = a p := by
  choose b hb using fun p : InteriorPrime J => residueAt_surjective p.val (a p)
  obtain ⟨z, hz, he⟩ := exists_admissible_approximation J hS 1 b
  refine ⟨z, hz, fun p hp => ?_⟩
  have h := residueAt_eq_zero_of_mem p.val _ (he p hp)
  rw [map_sub, hb] at h
  exact sub_eq_zero.mp h

include hS in
/-- Every class has a representative supported away from a prescribed finite set. -/
theorem exists_move_of_finite (b : BranchTerms J) :
    ∃ c : BranchTerms J, (∀ p ∈ S, c p = 0) ∧ b - c ∈ branchRelations J := by
  obtain ⟨z, hz, he⟩ := exists_admissible_residues J hS (fun p => b p)
  refine ⟨b - restrictResidues J (residues R z), fun p hp => ?_, ?_⟩
  · rw [DFinsupp.sub_apply, restrictResidues_apply, residues_apply, he p hp, sub_self]
  · rw [sub_sub_cancel]
    exact (mem_branchRelations_iff J _).mpr ⟨z, hz, rfl⟩

end AlgebraicGeometry.RingMilnor.Surface
