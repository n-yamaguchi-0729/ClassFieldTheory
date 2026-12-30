/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNorm

/-!
# Reciprocity on the projective line

For any finite list of distinct closed points of the affine line
containing the support of the residues, the sum of the transfers is
the negative of the residue at infinity. This formulation allows one
to index by the factors of a single polynomial.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Stacks.Chow Stacks.Chow.MonicIrreducibleOfDegree

attribute [local instance] Ideal.Quotient.field

variable {F : Type u} [Field F] {ι : Type v} [Fintype ι] {d : ι → ℕ}
    (p : ∀ i, MonicIrreducibleOfDegree F (d i))
    (hi : Function.Injective (fun i => poly (p i)))
    (x : MilnorKRing (RatFunc F))
    (hx : ∀ m (q : MonicIrreducibleOfDegree F m),
      (∀ i, poly q ≠ poly (p i)) → monicIrreducibleResidue q x = 0)

include hi hx in
theorem transfer_sum :
    ∑ i, simpleMilnorNorm (p i) (monicIrreducibleResidue (p i) x) =
      -infinityResidueRing F x := by
  classical
  choose z hz using fun i =>
    exists_isSingleResidueLift_ring' (p i) (monicIrreducibleResidue (p i) x)
  have he (i) : monicIrreducibleResidue (p i) (x - ∑ j, z j) = 0 := by
    rw [map_sub, map_sum, Finset.sum_eq_single i]
    · rw [(hz i).1, sub_self]
    · intro j _ hj
      exact (hz j).2 _ _ (fun h => hj (hi h.symm))
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hz' : infinityResidueRing F (x - ∑ j, z j) = 0 := by
    apply infinityResidueRing_eq_zero_of_mem_milnorKPolyFiltration_zero
    apply mem_milnorKPolyFiltration_zero_of_forall_monicIrreducibleResidue_eq_zero
    intro m q
    by_cases hs : ∃ i, poly q = poly (p i)
    · obtain ⟨i, h⟩ := hs
      exact monicIrreducibleResidue_eq_zero_of_poly_eq h.symm (he i)
    · have ht : ∀ i, poly q ≠ poly (p i) := fun i h => hs ⟨i, h⟩
      rw [map_sub, hx _ _ ht, map_sum, Finset.sum_eq_zero (fun i _ => (hz i).2 _ _ (ht i)),
        sub_self]
  rw [map_sub, map_sum, sub_eq_zero] at hz'
  rw [hz', ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => simpleMilnorNorm_eq (hz i)

end AlgebraicGeometry.RingMilnor.BassTate
