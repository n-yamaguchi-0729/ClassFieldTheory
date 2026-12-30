/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceAuxiliaryIdeal

/-! # Finite precision for relations at a normal surface point

On a finite collection of interior branches a single power of the maximal
ideal suffices to produce a relation on each branch separately.
-/

@[expose] public section

noncomputable section

universe u v

open Stacks.Chow IsLocalRing

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (J : Ideal R)

theorem mem_branchRelations_of_forall_put (b : BranchTerms J)
    (hb : ∀ p, putBranch J p (b p) ∈ branchRelations J) : b ∈ branchRelations J := by
  classical
  have he : ∑ p ∈ b.support, putBranch J p (b p) = b := by
    simp only [putBranch_eq_of]
    exact DFinsupp.sum_single
  rw [← he]
  exact AddSubgroup.sum_mem _ fun p _ => hb p

variable [IsLocalRing R] (hdim : ringKrullDim R = 2)

include hdim in
theorem exists_relation_depth {ι : Type v} [Finite ι] (q : ι → InteriorPrime J) :
    ∃ n : ℕ, (∀ i, ¬ maximalIdeal R ^ n ≤ (q i).val.val.asIdeal) ∧
      ∀ i a, a ∈ branchPrincipal (maximalIdeal R ^ n) (q i).val →
        putBranch J (q i) a ∈ branchRelations J := by
  let := Fintype.ofFinite ι
  choose L hL hr using fun i => exists_deep_single J (q i)
  choose n hn using fun i => exists_pow_le_branch_sup (L i) (q i).val hdim (hL i)
  refine ⟨Finset.univ.sup n, fun i h => ?_, fun i a ha => ?_⟩
  · have he := (le_maximalIdeal_of_isPrime _).antisymm (Ideal.IsPrime.le_of_pow_le h)
    have ht := (q i).val.property
    rw [he, ← WithBot.coe_inj, maximalIdeal_height_eq_ringKrullDim, hdim] at ht
    exact (by decide : (2 : WithBot ℕ∞) ≠ ↑(1 : ℕ∞)) ht
  · obtain ⟨u, hu, rfl⟩ := exists_congruent_lift _ _ ha
    exact hr i _ (germ_mem_branchPrincipal_of_mem_sup _ _ u
      (hn i (Ideal.pow_le_pow_right (Finset.le_sup (f := n) (Finset.mem_univ i)) hu)))

end AlgebraicGeometry.RingMilnor.Surface
