/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.RealSpecialization.SimpleRoot

/-! # Lifting a simple root to a sequence of real algebraic roots -/

@[expose] public section

noncomputable section

open Filter Topology Polynomial

namespace RealSpecialization

variable {K : Type*} [Field K] (ι : K →+* ℝ) (φ : K →+* Sequences)
    (hφ : ∀ a, Approximates (φ a) (ι a))

include hφ

/-- Choose representatives of the coefficients. Pointwise convergence
and evaluation in the filter product hold for the same sequence. -/
theorem polynomial_representative (p : K[X]) :
    ∃ q : ℕ → AlgebraicReal[X],
      (∀ t : ℝ, Tendsto (fun n => ((q n).map (algebraMap AlgebraicReal ℝ)).eval t) along
        (𝓝 ((p.map ι).eval t))) ∧
      (∀ u : ℕ → AlgebraicReal,
        (p.map φ).eval (Germ.ofFun u) = Germ.ofFun (fun n => (q n).eval (u n))) := by
  induction p using Polynomial.induction_on with
  | C a =>
    obtain ⟨s, hs⟩ : ∃ s : ℕ → AlgebraicReal, (Germ.ofFun s : Sequences) = φ a := by
      exact Quotient.exists_rep (φ a)
    refine ⟨fun n => C (s n), fun t => ?_, fun u => ?_⟩
    · simp only [map_C, eval_C]
      exact (approximates_iff s _).mp (hs.symm ▸ hφ a)
    · simp only [map_C, eval_C]
      exact hs.symm
  | add p q hp hq =>
    obtain ⟨a, ha, he⟩ := hp
    obtain ⟨b, hb, hf⟩ := hq
    refine ⟨fun n => a n + b n, fun t => ?_, fun u => ?_⟩
    · simp only [Polynomial.map_add, eval_add]
      exact (ha t).add (hb t)
    · simp only [Polynomial.map_add, eval_add, he, hf]
      rfl
  | monomial d a hp =>
    obtain ⟨q, hq, he⟩ := hp
    rw [pow_succ, ← mul_assoc]
    refine ⟨fun n => q n * X, fun t => ?_, fun u => ?_⟩
    · rw [Polynomial.map_mul, map_X, eval_mul, eval_X]
      simp only [Polynomial.map_mul, eval_mul, map_X, eval_X] at hq ⊢
      exact (hq t).mul tendsto_const_nhds
    · rw [Polynomial.map_mul, map_X, eval_mul, eval_X, he]
      simp only [eval_mul, eval_X]
      rfl

theorem approximates_eval (p : K[X]) {s : Sequences} {x : ℝ} (hs : Approximates s x) :
    Approximates ((p.map φ).eval s) ((p.map ι).eval x) := by
  induction p using Polynomial.induction_on with
  | C a => simpa only [map_C, eval_C] using hφ a
  | add p q hp hq =>
    simp only [Polynomial.map_add, eval_add]
    exact hp.add hq
  | monomial d a hp =>
    rw [pow_succ, ← mul_assoc]
    simpa only [Polynomial.map_mul, eval_mul, map_X, eval_X] using hp.mul hs

omit hφ in
private theorem algebraic_of_eval_eq_zero (p : AlgebraicReal[X]) (x : ℝ)
    (hp : p.map (algebraMap AlgebraicReal ℝ) ≠ 0)
    (hx : (p.map (algebraMap AlgebraicReal ℝ)).eval x = 0) :
    x ∈ AlgebraicReal := by
  have ha : IsAlgebraic AlgebraicReal x :=
    ⟨p, by rintro rfl; simp only [Polynomial.map_zero, ne_eq,
        not_true_eq_false] at hp, by rwa [aeval_def, ← eval_map]⟩
  exact mem_algebraicClosure_iff.mpr (ha.restrictScalars ℚ)

/-- A simple root over the reals can be matched by real algebraic
roots satisfying the polynomial exactly in the filter product. -/
theorem exists_root_approximation (p : K[X]) (x : ℝ) (hx : (p.map ι).eval x = 0)
    (hd : (p.map ι).derivative.eval x ≠ 0) :
    ∃ s : Sequences, Approximates s x ∧ (p.map φ).eval s = 0 := by
  classical
  obtain ⟨q, hq, he⟩ := polynomial_representative ι φ hφ p
  obtain ⟨y, hy, hr⟩ := approximate_root _ _ hx hd
    (fun n => (q n).map (algebraMap AlgebraicReal ℝ)) hq
  let u (n : ℕ) : AlgebraicReal := if h : y n ∈ AlgebraicReal then ⟨y n, h⟩ else 0
  have hu : ∀ᶠ n in along, (u n : ℝ) = y n := by
    filter_upwards [hr] with n hn
    simp only [u, dite_eq_left (algebraic_of_eval_eq_zero (q n) (y n) hn.1 hn.2)]
  refine ⟨Germ.ofFun u, (approximates_iff _ _).mpr (hy.congr' (EventuallyEq.symm hu)), ?_⟩
  rw [he]
  change (Germ.ofFun _ : Sequences) = Germ.ofFun (fun _ => 0)
  apply Germ.coe_eq.mpr
  filter_upwards [hr, hu] with n hn he
  apply (algebraMap AlgebraicReal ℝ).injective
  rw [map_zero, ← eval_map_apply]
  change ((q n).map _).eval (u n : ℝ) = 0
  rw [he]
  exact hn.2

end RealSpecialization
