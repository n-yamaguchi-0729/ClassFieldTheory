/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.SemilocalUnit
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Patching a family of elements of an ideal modulo the closed fibres -/

@[expose] public section

universe u

namespace Ideal

variable {R : Type u} [CommRing R] [Finite (MaximalSpectrum R)] {I J : Ideal R}

private theorem exists_maximal_indicator (m : MaximalSpectrum R) :
    ∃ e : R, e - 1 ∈ m.asIdeal ∧ ∀ p : MaximalSpectrum R, p ≠ m → e ∈ p.asIdeal := by
  classical
  let := Fintype.ofFinite (MaximalSpectrum R)
  have hc (p : MaximalSpectrum R) (hp : p ∈ ({m} : Finset (MaximalSpectrum R))ᶜ) :
      IsCoprime m.asIdeal p.asIdeal := by
    have hn : p ≠ m := Finset.mem_singleton.not.mp (Finset.mem_compl.mp hp)
    exact isCoprime_of_isMaximal fun h => hn (MaximalSpectrum.ext h.symm)
  obtain ⟨u, hu, e, he, h⟩ := (isCoprime_biInf hc).exists
  refine ⟨e, ?_, fun p hp => ?_⟩
  · rw [← h, sub_add_cancel_right]
    exact m.asIdeal.neg_mem hu
  · simp only [Submodule.mem_iInf, Finset.mem_compl, Finset.mem_singleton] at he
    exact he p hp

/-- A simultaneous lift of elements in all the closed fibres of an ideal. -/
theorem exists_sub_mem_maximal_mul (a : MaximalSpectrum R → I) :
    ∃ x ∈ I, ∀ p : MaximalSpectrum R, x - (a p : R) ∈ p.asIdeal * I := by
  classical
  let := Fintype.ofFinite (MaximalSpectrum R)
  choose e he hd using (exists_maximal_indicator (R := R))
  let f (p : MaximalSpectrum R) := e p * (a p : R)
  refine ⟨∑ p, f p, I.sum_mem (fun p _ => I.mul_mem_left _ (a p).property), fun p => ?_⟩
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ p), add_sub_right_comm]
  apply Ideal.add_mem
  · rw [show f p = _ from rfl, ← sub_one_mul]
    exact Ideal.mul_mem_mul (he p) (a p).property
  · exact (p.asIdeal * I).sum_mem fun m hm =>
      Ideal.mul_mem_mul (hd m p (Finset.mem_erase.mp hm).1.symm) (a m).property

end Ideal
