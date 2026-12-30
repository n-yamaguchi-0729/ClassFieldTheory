/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceGermPrecision

/-! # Simultaneous fractions on finitely many possibly singular branches

Separate the branches with elements lying on all but one. A common
numerator and denominator can then be found by adding the weighted
representatives. This requires no assumptions on branch intersections.
-/

@[expose] public section

noncomputable section

universe u v

open Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {ι : Type v} [Finite ι]
    (q : ι → HeightOnePrime R) (hq : Function.Injective q)

include hq in
theorem exists_separating_element (i : ι) :
    ∃ c : R, c ∉ (q i).val.asIdeal ∧ ∀ j, j ≠ i → c ∈ (q j).val.asIdeal := by
  classical
  let := Fintype.ofFinite ι
  have hex (j : ι) : ∃ c : R, c ∉ (q i).val.asIdeal ∧ (j ≠ i → c ∈ (q j).val.asIdeal) := by
    by_cases h : j = i
    · exact ⟨1, Ideal.notMem_of_isUnit _ isUnit_one, fun e => (e h).elim⟩
    have hn : ¬ (q j).val.asIdeal ≤ (q i).val.asIdeal := fun e => h (hq
      (Subtype.ext (PrimeSpectrum.ext (Ideal.eq_of_le_of_height_le _ e
        ((q i).property.le.trans (q j).property.ge)))))
    obtain ⟨c, hc, hi⟩ := Set.not_subset.mp hn
    exact ⟨c, hi, fun _ => hc⟩
  choose c hc ht using hex
  refine ⟨∏ j, c j, ?_, fun j h => Ideal.prod_mem _ (Finset.mem_univ j) (ht j h)⟩
  exact (q i).val.asIdeal.primeCompl.prod_mem (fun j _ => hc j)

variable {q}

omit [IsNoetherianRing R] in
private theorem sum_separated (c : ι → R)
    (hc : ∀ i, c i ∉ (q i).val.asIdeal) (ht : ∀ i j, j ≠ i → c i ∈ (q j).val.asIdeal)
    (x : ι → R) (hx : ∀ i, x i ∉ (q i).val.asIdeal) :
    ∃ a : R, ∀ i, ∃ h : a ∉ (q i).val.asIdeal,
      germ (q i) a h = germ (q i) (c i) (hc i) + germ (q i) (x i) (hx i) := by
  let := Fintype.ofFinite ι
  refine ⟨∑ j, c j * x j, fun i => ?_⟩
  have h : (∑ j, c j * x j) - c i * x i ∈ (q i).val.asIdeal := by
    rw [← Ideal.Quotient.eq, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    intro j _ hj
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right _ _ (ht j i hj.symm))
  have hn := (q i).val.isPrime.mul_notMem (hc i) (hx i)
  have hn' : (∑ j, c j * x j) ∉ (q i).val.asIdeal := fun h' =>
    hn (by simpa only [sub_sub_cancel] using (q i).val.asIdeal.sub_mem h' h)
  exact ⟨hn', (germ_congr _ hn' hn h).trans (germ_mul _ (hc i) (hx i) hn)⟩

variable (q)

include hq in
theorem exists_simultaneous_germs (z : ∀ i, Additive (Kappa (q i))ˣ) :
    ∃ a b : R, ∀ i, ∃ (ha : a ∉ (q i).val.asIdeal) (hb : b ∉ (q i).val.asIdeal),
      germ (q i) a ha - germ (q i) b hb = z i := by
  choose c hc ht using exists_separating_element q hq
  choose x y hx hy he using fun i => exists_germ_sub (q i) (z i)
  obtain ⟨a, ha⟩ := sum_separated (q := q) c hc ht x hx
  obtain ⟨b, hb⟩ := sum_separated (q := q) c hc ht y hy
  refine ⟨a, b, fun i => ?_⟩
  obtain ⟨ha, h⟩ := ha i
  obtain ⟨hb, h'⟩ := hb i
  exact ⟨ha, hb, by rw [h, h', add_sub_add_left_eq_sub, he]⟩

end AlgebraicGeometry.RingMilnor.Surface
