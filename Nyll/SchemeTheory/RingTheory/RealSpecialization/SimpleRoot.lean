/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.RealSpecialization.Approximation
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Persistence of a simple real root under pointwise polynomial approximation -/

@[expose] public section

noncomputable section

open Filter Topology Polynomial

namespace RealSpecialization

/-- A simple real root has arbitrarily small sign-changing intervals around it. -/
theorem sign_change (p : ℝ[X]) (x : ℝ) (hx : p.eval x = 0)
    (hd : p.derivative.eval x ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < ε ∧ p.eval (x - d) * p.eval (x + d) < 0 := by
  obtain ⟨q, rfl⟩ := (dvd_iff_isRoot.mpr (show p.IsRoot x from hx))
  have hn : q.eval x ≠ 0 := by
    simpa [derivative_mul, map_sub] using hd
  let f (d : ℝ) := q.eval (x - d) * q.eval (x + d)
  have hc : Continuous f :=
    (q.continuous.comp (continuous_const.sub continuous_id)).mul
      (q.continuous.comp (continuous_const.add continuous_id))
  have hf : 0 < f 0 := by simpa only [f, sub_zero, add_zero] using mul_self_pos.mpr hn
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt (lt_mem_nhds hf))
  obtain ⟨d, h₁, h₂⟩ := exists_between (lt_min he hδ)
  have hq : 0 < f d := hs (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h₁]
    exact (lt_min_iff.mp h₂).2)
  refine ⟨d, h₁, (lt_min_iff.mp h₂).1, ?_⟩
  rw [eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C]
  calc
    _ = -(d * d) * f d := by unfold f; ring
    _ < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos h₁ h₁)) hq

private theorem exists_root_near (q : ℝ[X]) (x d : ℝ) (hd : 0 < d)
    (hs : q.eval (x - d) * q.eval (x + d) < 0) :
    q ≠ 0 ∧ ∃ y, q.IsRoot y ∧ dist y x ≤ d := by
  have hle : x - d ≤ x + d := by linarith
  have h : ∃ t ∈ Set.Icc (x - d) (x + d), q.eval t = 0 := by
    rcases mul_neg_iff.mp hs with ⟨h, g⟩ | ⟨h, g⟩
    · exact intermediate_value_Icc' hle q.continuousOn ⟨g.le, h.le⟩
    · exact intermediate_value_Icc hle q.continuousOn ⟨h.le, g.le⟩
  obtain ⟨t, ⟨h₁, h₂⟩, ht⟩ := h
  refine ⟨by rintro rfl; simp only [eval_zero, mul_zero, lt_self_iff_false] at hs, t, ht, ?_⟩
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

private theorem exists_nearest (q : ℝ[X]) (x : ℝ) :
    ∃ y : ℝ, ∀ z : ℝ, q ≠ 0 → q.IsRoot z → q.IsRoot y ∧ dist y x ≤ dist z x := by
  classical
  by_cases h : q.roots.toFinset.Nonempty
  · obtain ⟨y, hy, he⟩ := q.roots.toFinset.exists_min_image (fun t => dist t x) h
    exact ⟨y, fun z hn hz => ⟨isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy),
      he z (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hz))⟩⟩
  · exact ⟨0, fun z hn hz => (h ⟨z, Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hz)⟩).elim⟩

/-- Degree bounds on the approximating polynomials are unnecessary.
A nearest root gives one choice working for all neighborhoods. -/
theorem approximate_root (p : ℝ[X]) (x : ℝ) (hx : p.eval x = 0)
    (hd : p.derivative.eval x ≠ 0) (q : ℕ → ℝ[X])
    (h : ∀ t, Tendsto (fun n => (q n).eval t) along (𝓝 (p.eval t))) :
    ∃ y : ℕ → ℝ, Tendsto y along (𝓝 x) ∧ ∀ᶠ n in along, q n ≠ 0 ∧ (q n).eval (y n) = 0 := by
  choose y hy using fun n => exists_nearest (q n) x
  have ht (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ n in along, (q n ≠ 0 ∧ (q n).eval (y n) = 0) ∧ dist (y n) x < ε := by
    obtain ⟨d, h₁, h₂, hs⟩ := sign_change p x hx hd he
    filter_upwards [((h (x - d)).mul (h (x + d))).eventually (gt_mem_nhds hs)] with n hn
    obtain ⟨hne, z, hz, hzx⟩ := exists_root_near (q n) x d h₁ hn
    obtain ⟨hr, hyz⟩ := hy n z hne hz
    exact ⟨⟨hne, hr⟩, lt_of_le_of_lt (hyz.trans hzx) h₂⟩
  exact ⟨y, Metric.tendsto_nhds.mpr (fun ε he => (ht ε he).mono (fun _ a => a.2)),
    (ht 1 one_pos).mono fun _ a => a.1⟩

end RealSpecialization
