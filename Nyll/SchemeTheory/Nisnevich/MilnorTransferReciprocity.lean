/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferLine
public import Nyll.SchemeTheory.Nisnevich.MilnorTransferSum

/-!
# Reciprocity on the projective line in the first-slot convention

The sum uses the ordinary Milnor norm at each affine point. We isolate
its comparison with the polynomial transfer in the weight of interest.
All signs from changing the slot of a uniformizer then cancel together.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Stacks.Chow Stacks.Chow.MonicIrreducibleOfDegree

attribute [local instance] Ideal.Quotient.field quotient_finite

variable {F : Type u} [Field F] {n : ℕ}

/-- Agreement of the field norm and the polynomial transfer in a fixed weight. -/
def UsesSimpleTransfer (F : Type u) [Field F] (n : ℕ) : Prop :=
  ∀ {d : ℕ} (p : MonicIrreducibleOfDegree F d)
    (x : K (Polynomial F ⧸ Ideal.span {poly p}) n),
    simpleMilnorNorm p (toMilnorRing _ n x) =
      toMilnorRing F n (fieldNorm F (Polynomial F ⧸ Ideal.span {poly p}) n x)

theorem usesSimpleTransfer_zero (F : Type u) [Field F] : UsesSimpleTransfer F 0 := by
  intro d p x
  rw [toMilnorRing_fieldNorm, toMilnorRing_zero_degree, map_zsmul, map_zsmul,
    simpleMilnorNorm_one, milnorKNormRing_one, finrank_quotient_span_eq_natDegree, natDegree_eq]

theorem usesSimpleTransfer_one (F : Type u) [Field F] : UsesSimpleTransfer F 1 := by
  intro d p x
  rw [toMilnorRing_fieldNorm, toMilnorRing_one_degree, simpleMilnorNorm_milnorKSymbol,
    milnorKNormRing_milnorKSymbol]

variable (hs : UsesSimpleTransfer F n)

include hs

theorem transfer_affineResidue {d : ℕ} (p : MonicIrreducibleOfDegree F d)
    (x : K (RatFunc F) (n + 1)) :
    simpleMilnorNorm p (monicIrreducibleResidue p (toMilnorRing _ (n + 1) x)) =
      (-1 : ℤ) ^ n • toMilnorRing F n
        (fieldNorm F (Polynomial F ⧸ Ideal.span {poly p}) n (affineResidue p n x)) := by
  rw [monicIrreducibleResidue_toMilnorRing, map_zsmul, hs]

theorem projectiveLine_finite_sum {ι : Type v} [Fintype ι] {d : ι → ℕ}
    (p : ∀ i, MonicIrreducibleOfDegree F (d i))
    (hi : Function.Injective (fun i => poly (p i))) (x : K (RatFunc F) (n + 1))
    (hx : ∀ m (q : MonicIrreducibleOfDegree F m),
      (∀ i, poly q ≠ poly (p i)) → affineResidue q n x = 0) :
    (∑ i, fieldNorm F (Polynomial F ⧸ Ideal.span {poly (p i)}) n
      (affineResidue (p i) n x)) + infinityResidue F n x = 0 := by
  have he := transfer_sum p hi (toMilnorRing _ (n + 1) x)
    fun m q hq => (affineResidue_eq_zero_iff q x).mp (hx m q hq)
  simp only [transfer_affineResidue hs, infinityResidueRing_toMilnorRing] at he
  rw [← Finset.smul_sum, ← smul_neg] at he
  have ht := congrArg ((-1 : ℤ) ^ n • ·) he
  simp only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at ht
  apply toMilnorRing_injective
  rw [map_add, map_sum, map_zero, ht, neg_add_cancel]

theorem projectiveLine_reciprocity (x : K (RatFunc F) (n + 1)) :
    (∑ᶠ q : Σ d, MonicIrreducibleOfDegree F d,
      fieldNorm F (Polynomial F ⧸ Ideal.span {poly q.2}) n (affineResidue q.2 n x)) +
      infinityResidue F n x = 0 := by
  classical
  let s := (finite_affineResidue x).toFinset
  have hm (q : Σ d, MonicIrreducibleOfDegree F d) :
      q ∈ s ↔ affineResidue q.2 n x ≠ 0 := (finite_affineResidue x).mem_toFinset
  have he := projectiveLine_finite_sum hs (d := fun i : s => i.val.1)
    (fun i => i.val.2) (sigma_poly_injective.comp Subtype.val_injective) x
    (fun m q hq => by_contra fun hn => hq ⟨⟨m, q⟩, (hm _).mpr hn⟩ rfl)
  rw [finsum_eq_sum_of_support_subset _ (s := s), ← Finset.sum_attach]
  · exact he
  · intro q hq
    exact (hm q).mpr fun h => hq (by dsimp only; rw [h, map_zero])

end AlgebraicGeometry.RingMilnor.BassTate
