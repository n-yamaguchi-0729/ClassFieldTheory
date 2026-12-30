/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Factors
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Separable closedness of fields of germs

A separable irreducible polynomial over an ultrapower has representatives
which are almost everywhere irreducible of the same degree with nonzero
derivative. Over a separably closed field these representatives have degree
one. The same argument works with no bound on the characteristic.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

variable {K I : Type*} [Field K] {D : Ultrafilter I}

/-- A polynomial over an ultrapower admits polynomial representatives
whose degrees are bounded everywhere by its own degree. -/
theorem exists_polynomial_representatives (p : (Germ D.toFilter K)[X]) :
    ∃ f : I → K[X], (∀ n, p.coeff n = Germ.coeRingHom D.toFilter (fun i ↦ (f i).coeff n)) ∧
      ∀ i, (f i).natDegree ≤ p.natDegree := by
  have hex (n : ℕ) : ∃ a : I → K, p.coeff n = Germ.coeRingHom D.toFilter a := by
    induction p.coeff n using Germ.inductionOn with
    | _ g => exact ⟨g, rfl⟩
  choose a ha using hex
  let f := fun i ↦ ∑ n ∈ Finset.range (p.natDegree + 1), C (a n i) * X ^ n
  have hf (i : I) (n : ℕ) :
      (f i).coeff n = if n < p.natDegree + 1 then a n i else 0 := by
    simp only [f, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  refine ⟨f, fun n ↦ ?_, fun i ↦ natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_⟩
  · by_cases hn : n < p.natDegree + 1
    · simp only [hf, ite_eq_left hn]
      exact ha n
    · simp only [hf, ite_eq_right hn, coeff_eq_zero_of_natDegree_lt (Nat.le_of_not_gt hn)]
      rfl
  · exact (hf i n).trans (ite_eq_right (Nat.not_lt.mpr hn))

/-- Nonvanishing of the derivative of a polynomial over germs is detected
on the representing family, even in positive characteristic. -/
theorem eventually_derivative_ne_zero_of_coeff (p : (Germ D.toFilter K)[X]) (f : I → K[X])
    (hc : ∀ n, p.coeff n = Germ.coeRingHom D.toFilter (fun i ↦ (f i).coeff n))
    (hp : derivative p ≠ 0) : ∀ᶠ i in D.toFilter, derivative (f i) ≠ 0 := by
  let n := (derivative p).natDegree
  have hn : (derivative p).coeff n ≠ 0 := (coeff_natDegree.trans_ne
    (leadingCoeff_ne_zero.mpr hp))
  rw [coeff_derivative, hc] at hn
  have he : ∀ᶠ i in D.toFilter, (derivative (f i)).coeff n ≠ 0 := by
    rw [← germ_ne_zero_iff]
    simp only [coeff_derivative]
    change Germ.coeRingHom D.toFilter ((fun i ↦ (f i).coeff (n + 1)) * ((n : I → K) + 1)) ≠ 0
    rw [map_mul, map_add, map_natCast, map_one]
    exact hn
  exact he.mono fun i hi heq ↦ hi (by rw [heq, coeff_zero])

/-- Ultrapowers of separably closed fields are separably closed. -/
theorem isSepClosed_germ [IsSepClosed K] (D : Ultrafilter I) :
    IsSepClosed (Germ D.toFilter K) := by
  apply IsSepClosed.of_exists_root
  intro p _ hp hs
  obtain ⟨f, hc, hd⟩ := exists_polynomial_representatives p
  have hi := eventually_irreducible_of_coeff p f hc p.natDegree hd hp
  have hder := eventually_derivative_ne_zero_of_coeff p f hc
    ((separable_iff_derivative_ne_zero hp).mp hs)
  have hn : p.coeff p.natDegree ≠ 0 := by
    rw [coeff_natDegree, leadingCoeff_ne_zero]
    exact hp.ne_zero
  rw [hc, germ_ne_zero_iff] at hn
  obtain ⟨i, hirr, hne, htop⟩ := (hi.and (hder.and hn)).exists
  have hdeg := IsSepClosed.degree_eq_one_of_irreducible K hirr
    ((separable_iff_derivative_ne_zero hirr).mpr hne)
  apply exists_root_of_natDegree_eq_one
  exact (le_antisymm (le_natDegree_of_ne_zero htop) (hd i)).trans
    (natDegree_eq_of_degree_eq_some hdeg)

end HilbertianFields
