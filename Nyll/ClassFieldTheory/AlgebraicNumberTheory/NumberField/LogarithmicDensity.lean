/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.EulerProduct

/-! # Real weights for Frobenius density over the integers -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace ArithmeticDensity

/-- Dirichlet weight at a closed point of cardinality `n`. -/
def term (s : ℝ) (n : ℕ) : ℝ := ((n : ℝ) ^ s)⁻¹

/-- Logarithmic normalization at the pole. -/
def scale (s : ℝ) : ℝ := -Real.log (s - 1)

theorem tendsto_scale : Tendsto scale (𝓝[>] 1) atTop := by
  have h : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (1 : ℝ))
        (s := Set.Ioi 1))).sub_const (1 : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr hs
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h)

theorem term_nonneg (s : ℝ) (n : ℕ) : 0 ≤ term s n := by unfold term; positivity

theorem term_le_inv {s : ℝ} (hs : 1 ≤ s) {n : ℕ} (hn : 2 ≤ n) :
    term s n ≤ (n : ℝ)⁻¹ := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact inv_anti₀ (by linarith) (Real.self_le_rpow_of_one_le (by linarith) hs)

theorem term_le_half {s : ℝ} (hs : 1 ≤ s) {n : ℕ} (hn : 2 ≤ n) :
    term s n ≤ 1 / 2 := by
  rw [one_div]
  exact (term_le_inv hs hn).trans (inv_anti₀ (by norm_num) (by exact_mod_cast hn))

theorem term_sq_le {s : ℝ} (hs : 1 ≤ s) {n : ℕ} (hn : 2 ≤ n) :
    term s n ^ 2 ≤ term 2 n := by
  unfold term at *
  rw [Real.rpow_two, ← inv_pow]
  exact pow_le_pow_left₀ (term_nonneg s n) (term_le_inv hs hn) _

theorem log_bound {x : ℝ} (hx' : x ≤ 1 / 2) :
    0 ≤ -Real.log (1 - x) - x ∧ -Real.log (1 - x) - x ≤ 2 * x ^ 2 := by
  have h : 0 < 1 - x := by linarith
  constructor
  · linarith [Real.log_le_sub_one_of_pos h]
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at ht
  have he : (1 - x)⁻¹ ≤ 2 * x ^ 2 + x + 1 := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]
  linarith

/-- Uniformly bounded corrections do not change the normalized limit. -/
theorem tendsto_div_scale_of_bounded {f g : ℝ → ℝ} {a C : ℝ}
    (h : Tendsto (fun s ↦ f s / scale s) (𝓝[>] 1) (𝓝 a))
    (hb : ∀ᶠ s in 𝓝[>] 1, 0 ≤ f s - g s ∧ f s - g s ≤ C) :
    Tendsto (fun s ↦ g s / scale s) (𝓝[>] 1) (𝓝 a) := by
  have ht : Tendsto (fun s ↦ (f s - g s) / scale s) (𝓝[>] 1) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_scale)
    · filter_upwards [hb, tendsto_scale.eventually (eventually_ge_atTop 0)] with s hs hp
      exact div_nonneg hs.1 hp
    · filter_upwards [hb, tendsto_scale.eventually (eventually_ge_atTop 0)] with s hs hp
      exact div_le_div_of_nonneg_right hs.2 hp
  simpa only [sub_div, sub_sub_cancel, sub_zero] using h.sub ht

end ArithmeticDensity
