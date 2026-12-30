/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.Degree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! # Prime-by-prime choice of closed points from a degree-one cycle -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ZeroCycle

variable {X S : Scheme.{u}} (p : X ⟶ S) (a : ZeroCycle X)

/-- For each prime a cycle of degree one contains a closed point whose
residue degree is prime to that prime. -/
theorem exists_coprime_residueDegree_of_degree_one (ha : degree p a = 1)
    {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ x ∈ a.support, Nat.Coprime (p.residueDegree x.val) ℓ := by
  by_contra! h
  have hd : (ℓ : ℤ) ∣ degree p a := by
    rw [degree, lift_apply, Finsupp.sum]
    refine Finset.dvd_sum fun x hx ↦ ?_
    rw [zsmul_eq_mul]
    have hdx : ℓ ∣ p.residueDegree x.val := by
      by_contra hnd
      exact h x hx (hℓ.coprime_iff_not_dvd.mpr hnd).symm
    exact dvd_mul_of_dvd_right (by exact_mod_cast hdx) _
  rw [ha] at hd
  exact hℓ.not_dvd_one (by exact_mod_cast hd)

/-- To show vanishing by descent, it is enough to avoid a single prime
at a time, chosen coprime to the degree of a closed point. -/
theorem eq_zero_of_coprime_annihilators_of_degree_one (ha : degree p a = 1)
    {G : Type*} [AddCommGroup G] (g : G)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ∀ x ∈ a.support, Nat.Coprime (p.residueDegree x.val) ℓ →
      ∃ n : ℕ, Nat.Coprime n ℓ ∧ n • g = 0) :
    g = 0 := by
  apply AddMonoid.addOrderOf_eq_one_iff.mp
  by_contra hne
  obtain ⟨ℓ, hℓ, hd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨x, hx, hc⟩ := exists_coprime_residueDegree_of_degree_one p a ha hℓ
  obtain ⟨n, hn, hz⟩ := h ℓ hℓ x hx hc
  exact (hℓ.coprime_iff_not_dvd.mp hn.symm)
    (hd.trans (addOrderOf_dvd_of_nsmul_eq_zero hz))

end AlgebraicGeometry.ZeroCycle
