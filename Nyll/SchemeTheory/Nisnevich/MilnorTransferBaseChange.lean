/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferSum
public import Nyll.SchemeTheory.Nisnevich.MilnorTransferInfinity
public import Nyll.SchemeTheory.Nisnevich.MilnorTransferSupport

/-!
# Bass–Tate transfer after an arbitrary extension of the base field

For an irreducible polynomial, extend the coefficients and enumerate
its distinct irreducible factors. The transfer after extending scalars
is the sum of transfers at the new factors weighted by their respective
multiplicities. The statement includes inseparable polynomials.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open IsLocalRing Stacks.Chow Stacks.Chow.MonicIrreducibleOfDegree

attribute [local instance] Ideal.Quotient.field
  isDiscreteValuationRing_localizationAtPrime_polynomial

variable {F E : Type u} [Field F] [Field E] (φ : F →+* E)

local notation "P" => Polynomial.mapRingHom φ
local notation "R" => RatFunc F
local notation "S" => RatFunc E

variable {ι : Type v} [Fintype ι] {d : ℕ} (p : MonicIrreducibleOfDegree F d)
    {e : ι → ℕ} (q : ∀ i, MonicIrreducibleOfDegree E (e i))
    (hi : Function.Injective (fun i => poly (q i)))
    (h : ∀ i, poly (q i) ∣ (poly p).map φ)
    (hs : ∀ m (r : MonicIrreducibleOfDegree E m), poly r ∣ (poly p).map φ →
      ∃ i, poly r = poly (q i))

include hi hs in
theorem simpleTransfer_baseChange (x : MilnorKRing (Polynomial F ⧸ Ideal.span {poly p})) :
    milnorKRingMap φ (simpleMilnorNorm p x) =
      ∑ i, multiplicity (poly (q i)) ((poly p).map φ) •
        simpleMilnorNorm (q i) (milnorKRingMap (factorMap φ (h i)) x) := by
  obtain ⟨y, hy⟩ := exists_isSingleResidueLift_ring' p x
  have he : ∀ m (r : MonicIrreducibleOfDegree E m),
      (∀ i, poly r ≠ poly (q i)) →
      monicIrreducibleResidue r (milnorKRingMap (ratMap φ) y) = 0 := by
    intro m r hr
    apply residue_ratMap_single_eq_zero φ hy
    rintro hd
    obtain ⟨i, hi'⟩ := hs m r hd
    exact hr i hi'
  rw [simpleMilnorNorm_eq hy, map_neg, ← infinityResidue_ratMap, ← transfer_sum q hi _ he]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [residue_ratMap φ (h i), hy.1, map_nsmul]

theorem simpleTransfer_baseChange_single {m : ℕ} (r : MonicIrreducibleOfDegree E m)
    (hr : poly r = (poly p).map φ) (x : MilnorKRing (Polynomial F ⧸ Ideal.span {poly p})) :
    milnorKRingMap φ (simpleMilnorNorm p x) =
      simpleMilnorNorm r (milnorKRingMap (factorMap φ (dvd_of_eq hr)) x) := by
  have hs (k : ℕ) (s : MonicIrreducibleOfDegree E k) (h' : poly s ∣ (poly p).map φ) :
      ∃ _ : Unit, poly s = poly r := by
    rw [← hr] at h'
    exact ⟨(), Polynomial.eq_of_monic_of_associated (monic s) (monic r)
      ((irreducible s).associated_of_dvd (irreducible r) h')⟩
  rw [simpleTransfer_baseChange φ p (e := fun _ : Unit => m) (fun _ => r)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => dvd_of_eq hr) hs, Fintype.sum_unique]
  have hm : multiplicity (poly r) ((poly p).map φ) = 1 := by
    rw [← hr]
    exact multiplicity_self ((irreducible r).prime.finiteMultiplicity_iff_ne_zero.mpr (ne_zero r))
  rw [hm, one_smul]

end AlgebraicGeometry.RingMilnor.BassTate
