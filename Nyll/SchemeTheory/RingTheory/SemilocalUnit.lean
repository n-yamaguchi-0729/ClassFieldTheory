/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Spectrum.Maximal.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Adjusting a generator away from its support in a semilocal ring -/

@[expose] public section

universe u

namespace Ideal

variable {R : Type u} [CommRing R] [Finite (MaximalSpectrum R)] {I J : Ideal R}

private theorem exists_one_away (J : Ideal R) :
    ∃ w ∈ J, ∀ m : MaximalSpectrum R, ¬ J ≤ m.asIdeal → 1 - w ∈ m.asIdeal := by
  classical
  let := Fintype.ofFinite (MaximalSpectrum R)
  let s := Finset.univ.filter (fun m : MaximalSpectrum R => ¬ J ≤ m.asIdeal)
  have hc (m : MaximalSpectrum R) (hm : m ∈ s) : IsCoprime J m.asIdeal := by
    rw [isCoprime_iff_sup_eq]
    by_contra hn
    exact (Finset.mem_filter.mp hm).2
      (le_sup_left.trans (m.isMaximal.eq_of_le hn le_sup_right).ge)
  obtain ⟨w, hw, r, hr, he⟩ := (isCoprime_biInf hc).exists
  refine ⟨w, hw, fun m hm => ?_⟩
  rw [← he, add_sub_cancel_left]
  simp only [Submodule.mem_iInf] at hr
  exact hr m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)

/-- In a semilocal ring an inverse modulo an ideal may always be taken
to be a unit of the original ring. -/
theorem exists_unit_mul_sub_one_mem {x : R} (h : IsCoprime (span {x}) J) :
    ∃ u : Rˣ, x * (u : R) - 1 ∈ J := by
  obtain ⟨z, hz, b, hb, he⟩ := h.exists
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
  obtain ⟨w, hw, hw'⟩ := exists_one_away J
  let v := a + (1 - a) * w
  have hv : x * v - 1 ∈ J := by
    rw [show v = _ from rfl, mul_add, ← he, add_sub_add_left_eq_sub]
    exact J.sub_mem (J.mul_mem_left _ (J.mul_mem_left _ hw)) hb
  have hu : IsUnit v := by
    by_contra hn
    obtain ⟨m, hm, he'⟩ := exists_le_maximal (span {v}) (span_singleton_ne_top hn)
    have hvm := (span_singleton_le_iff_mem m).mp he'
    have hm1 : (1 : R) ∈ m := by
      by_cases e : J ≤ m
      · exact (sub_sub_cancel (x * v) 1) ▸ m.sub_mem (m.mul_mem_left x hvm) (e hv)
      · have h' : 1 - v ∈ m := by
          rw [show v = _ from rfl, ← sub_sub, ← mul_one_sub]
          exact m.mul_mem_left _ (hw' ⟨m, hm⟩ e)
        exact (sub_add_cancel 1 v) ▸ m.add_mem h' hvm
    exact hm.ne_top ((eq_top_iff_one m).mpr hm1)
  exact ⟨hu.unit, hv⟩

end Ideal
