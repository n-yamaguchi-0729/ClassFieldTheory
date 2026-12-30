/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.LogarithmicDensity

/-! # Logarithmic asymptotics of the prime ideal series -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace ArithmeticDensity

open NumberField NumberField.IdealSeries IsDedekindDomain Ideal

variable (K : Type*) [Field K] [NumberField K]

local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Z" s:max => Complex.re (dedekindZeta K s)
local notation "q" v:max => absNorm (HeightOneSpectrum.asIdeal v)

theorem absNorm_two_le (v : Pl) : 2 ≤ q v := by
  have h1 := absNorm_eq_zero_iff.not.mpr v.ne_bot
  have h2 := absNorm_eq_one_iff.not.mpr v.isPrime.ne_top
  omega

theorem summable_primes :
    ∀ᶠ s : ℝ in 𝓝[>] 1, Summable (fun v : Pl ↦ term s (q v)) := by
  filter_upwards [eventually_hasSum K] with s h
  exact h.summable.comp_injective (i := fun v : Pl ↦ v.asIdeal)
    (fun _ _ he ↦ HeightOneSpectrum.ext he)

theorem summable_primes_two :
    Summable (fun v : Pl ↦ term 2 (q v)) := by
  obtain ⟨s, hs, h⟩ := ((summable_primes K).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))).exists
  refine Summable.of_nonneg_of_le (fun _ ↦ term_nonneg _ _) (fun v ↦ ?_) hs
  have hn := absNorm_two_le K v
  have hn' : (1 : ℝ) ≤ q v := by exact_mod_cast (by omega : 1 ≤ q v)
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_le_rpow_of_exponent_le hn' (show s ≤ 2 from le_of_lt h))

theorem hasSum_prime_log :
    ∀ᶠ s : ℝ in 𝓝[>] 1, HasSum (fun v : Pl ↦ -Real.log (1 - term s (q v)))
      (Real.log (Z s)) := by
  filter_upwards [eventually_hasSum K, self_mem_nhdsWithin,
    (tendsto_residue K).eventually (lt_mem_nhds (dedekindZeta_residue_pos K))] with s hz hs hp
  have hs' : 1 < s := hs
  have hZ : Z s ≠ 0 := right_ne_zero_of_mul (ne_of_gt hp)
  have hpos (v : Pl) : 1 - term s (q v) ≠ 0 := by
    linarith [term_le_half hs'.le (absNorm_two_le K v)]
  have ht := (tendsto_prod_mul hs' hz).log one_ne_zero
  rw [Real.log_one] at ht
  have ht' := tendsto_const_nhds (x := Real.log (Z s)) |>.sub ht
  rw [sub_zero] at ht'
  apply ht'.congr'
  filter_upwards with S
  change Real.log (Z s) - Real.log ((∏ v ∈ S, (1 - term s (q v))) * Z s) = _
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun v _ ↦ hpos v)) hZ,
    Real.log_prod fun v _ ↦ hpos v, Finset.sum_neg_distrib]
  ring

theorem tendsto_log_zeta :
    Tendsto (fun s : ℝ ↦ Real.log (Z s) / scale s) (𝓝[>] 1) (𝓝 1) := by
  have h := ((tendsto_residue K).log (dedekindZeta_residue_ne_zero K)).div_atTop tendsto_scale
  have h' := h.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at h'
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_residue K).eventually (lt_mem_nhds (dedekindZeta_residue_pos K)),
    tendsto_scale.eventually (eventually_gt_atTop 0)] with s hs hp hm
  have hZ : Z s ≠ 0 := right_ne_zero_of_mul (ne_of_gt hp)
  have hn : scale s ≠ 0 := ne_of_gt hm
  rw [Real.log_mul (ne_of_gt (sub_pos.mpr hs)) hZ, add_div,
    show Real.log (s - 1) = -scale s by simp only [scale, neg_neg], neg_div, div_self hn]
  ring

/-- The leading logarithmic coefficient is one, independent of the field. -/
theorem tendsto_primes :
    Tendsto (fun s ↦ (∑' v : Pl, term s (q v)) / scale s) (𝓝[>] 1) (𝓝 1) := by
  refine tendsto_div_scale_of_bounded (C := ∑' v : Pl, 2 * term 2 (q v)) (tendsto_log_zeta K) ?_
  filter_upwards [hasSum_prime_log K, summable_primes K, self_mem_nhdsWithin] with s hlog hs hu
  have ht : 1 < s := hu
  have hb (v : Pl) := log_bound (term_le_half ht.le (absNorm_two_le K v))
  have he := hlog.sub hs.hasSum
  rw [← he.tsum_eq]
  refine ⟨tsum_nonneg fun v ↦ (hb v).1,
    he.summable.tsum_le_tsum (fun v ↦ ?_) ((summable_primes_two K).mul_left 2)⟩
  exact (hb v).2.trans (mul_le_mul_of_nonneg_left
    (term_sq_le ht.le (absNorm_two_le K v)) (by norm_num))

end ArithmeticDensity
