/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.PrimeAsymptotic

/-! # Density of split points under finite projection -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace ArithmeticDensity

variable {X Y : Type*} {q : X → ℕ} {r : Y → ℕ}

/-- Partial Dirichlet sum with the common logarithmic normalization. -/
def proportion (q : X → ℕ) (S : Set X) (s : ℝ) : ℝ :=
  (∑' x, S.indicator (fun a ↦ term s (q a)) x) / scale s

/-- Residue degree at least two gives an error summable even at the pole. -/
theorem term_le_square {s : ℝ} (hs : 1 ≤ s) {m n : ℕ} (hn : 2 ≤ n) (hm : n ^ 2 ≤ m) :
    term s m ≤ term 2 n := by
  have hm' : 2 ≤ m := by nlinarith
  refine (term_le_inv hs hm').trans ?_
  rw [term, Real.rpow_two]
  have : 0 < n := by omega
  exact inv_anti₀ (by positivity) (by exact_mod_cast hm)

local notation "Yₓ" f:max x:max => {y // f y = x}

/-- A Galois fibre of size `d` contributes `d` copies of the prime when
it splits. All the other fibres contribute only a bounded error. -/
theorem PrimeAsymptotic.split (hq : PrimeAsymptotic q) (hr : PrimeAsymptotic r)
    (f : Y → X) [∀ x, Finite (Yₓ f x)] (S : Set X) {d : ℕ} (hd : 0 < d)
    (hc : ∀ x, Nat.card (Yₓ f x) ≤ d)
    (hs : ∀ x ∈ S, Nat.card (Yₓ f x) = d ∧ ∀ y : Yₓ f x, r y.val = q x)
    (hn : ∀ x ∉ S, ∀ y : Yₓ f x, q x ^ 2 ≤ r y.val) :
    Tendsto (proportion q S) (𝓝[>] 1) (𝓝 ((1 : ℝ) / d)) := by
  let u (s : ℝ) (x : X) := ∑' y : Yₓ f x, term s (r y.val)
  let v (s : ℝ) (x : X) := (d : ℝ) * S.indicator (fun a ↦ term s (q a)) x
  let b (x : X) := (d : ℝ) * term 2 (q x)
  have hb : Summable b := hq.square.mul_left _
  have hu (s : ℝ) (h : 1 ≤ s) (x : X) :
      0 ≤ u s x - v s x ∧ u s x - v s x ≤ b x := by
    by_cases hx : x ∈ S
    · obtain ⟨he, hp⟩ := hs x hx
      have hm : u s x = v s x := by
        unfold u v
        simp only [hp, tsum_const, he, nsmul_eq_mul, Set.indicator_of_mem hx]
      rw [hm, sub_self]
      exact ⟨le_rfl, mul_nonneg (Nat.cast_nonneg _) (term_nonneg _ _)⟩
    · have he : v s x = 0 := by simp only [v, Set.indicator_of_notMem hx, mul_zero]
      rw [he, sub_zero]
      refine ⟨tsum_nonneg fun _ ↦ term_nonneg _ _, ?_⟩
      calc
        u s x ≤ ∑' _ : Yₓ f x, term 2 (q x) :=
          Summable.of_finite.tsum_le_tsum
            (fun y ↦ term_le_square h (hq.two_le x) (hn x hx y)) Summable.of_finite
        _ ≤ b x := by
          rw [tsum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc x)) (term_nonneg _ _)
  have ht : Tendsto (fun s ↦ (∑' x, v s x) / scale s) (𝓝[>] 1) (𝓝 1) := by
    refine tendsto_div_scale_of_bounded (C := ∑' x, b x) hr.limit ?_
    filter_upwards [hq.summable, hr.summable, self_mem_nhdsWithin] with s hq' hr' h
    let e := Equiv.sigmaFiberEquiv f
    have hw := e.summable_iff.mpr hr'
    have he : (∑' y, term s (r y)) = ∑' x, u s x :=
      (e.tsum_eq (fun y ↦ term s (r y))).symm.trans hw.tsum_sigma
    have h₁ : Summable (u s) := hw.sigma
    have h₂ : Summable (v s) := (hq'.indicator S).mul_left _
    rw [he, ← h₁.tsum_sub h₂]
    have hs' : 1 < s := h
    exact ⟨tsum_nonneg fun x ↦ (hu s hs'.le x).1,
      (h₁.sub h₂).tsum_le_tsum (fun x ↦ (hu s hs'.le x).2) hb⟩
  apply (ht.div_const d).congr'
  filter_upwards with s
  unfold v proportion
  rw [tsum_mul_left, mul_div_assoc, mul_div_cancel_left₀ _ (by positivity : (d : ℝ) ≠ 0)]

end ArithmeticDensity
