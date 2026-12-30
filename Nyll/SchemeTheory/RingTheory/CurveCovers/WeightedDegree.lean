/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.SectionBounds

/-! # Pole order in a minimal basis

If the largest weighted degree cancels, keep only the leading terms of
that weight. Pivot on a vector of greatest weight among those terms.
The common power of the parameter divides out, lowering the pivot weight.
-/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k S T F : Type*} [Field k] [CommRing S] [CommRing T] [Field F]
  [Algebra k S] [Algebra k T] [Algebra k F] [Algebra k[X] S] [Algebra k[X] T]
  [IsScalarTower k k[X] S] [IsScalarTower k k[X] T]

namespace AffinePair

variable {P : AffinePair k S T F} {ι : Type*}

private lemma leading_pivot [Finite ι] (w : ι → ℕ) (v : ι → k[X]) (n : ℕ)
    (h : ∃ j, v j ≠ 0 ∧ n < (v j).natDegree + w j) :
    ∃ (m : ℕ) (i : ι) (q : ι → k[X]), n < m ∧ w i ≤ m ∧ IsUnit (q i) ∧
      ∀ j, v j - X ^ (m - w i) * q j ≠ 0 →
        (v j - X ^ (m - w i) * q j).natDegree + w j ≤ m - 1 := by
  classical
  let := Fintype.ofFinite ι
  let d (j : ι) := (v j).natDegree + w j
  let s := Finset.univ.filter fun j ↦ v j ≠ 0
  obtain ⟨j₀, hj₀, hd⟩ := h
  have hj : j₀ ∈ s := by
      simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, hj₀, not_false_eq_true, and_self, s]
  obtain ⟨a, ha, hmax⟩ := s.exists_max_image d ⟨_, hj⟩
  let m := d a
  have hm : n < m := lt_of_lt_of_le hd (hmax j₀ hj)
  let t := s.filter fun j ↦ d j = m
  obtain ⟨i, hi, hi'⟩ := t.exists_max_image w ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  obtain ⟨hi₀, hi₁⟩ := Finset.mem_filter.mp hi
  have hwi : w i ≤ m := hi₁ ▸ Nat.le_add_left _ _
  let q (j : ι) := if j ∈ t then C (v j).leadingCoeff * X ^ (w i - w j) else 0
  refine ⟨m, i, q, hm, hwi, ?_, ?_⟩
  · have hn : v i ≠ 0 := (Finset.mem_filter.mp hi₀).2
    simp only [hi, ↓reduceIte, tsub_self, pow_zero, mul_one, isUnit_map_iff, isUnit_iff_ne_zero,
        ne_eq, leadingCoeff_eq_zero, hn, not_false_eq_true, q]
  intro j
  by_cases htop : j ∈ t
  · have hj₁ := (Finset.mem_filter.mp htop).2
    have hj₂ := hi' j htop
    have he : m - w i + (w i - w j) = (v j).natDegree := by unfold d at hj₁; omega
    rw [show q j = _ from ite_eq_left htop, mul_left_comm, ← pow_add, he, self_sub_C_mul_X_pow]
    intro hne
    have hlt := (eraseLead_natDegree_lt_or_eraseLead_eq_zero (v j)).resolve_right hne
    unfold d at hj₁
    omega
  · rw [show q j = 0 from ite_eq_right htop, mul_zero, sub_zero]
    intro hn
    have hs : j ∈ s := by
        simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, hn, not_false_eq_true, and_self, s]
    have hlt : d j < m := lt_of_le_of_ne (hmax j hs) fun he ↦
      htop (Finset.mem_filter.mpr ⟨hs, he⟩)
    unfold d at hlt
    omega

/-- A minimal basis computes the pole bound coefficient by coefficient. -/
theorem Reduced.weighted_degree [Finite ι] (B : P.Reduced ι) {x : S} {n : ℕ}
    (hx : x ∈ P.sections n) (j : ι) (hj : B.b.repr x j ≠ 0) :
    (B.b.repr x j).natDegree + B.w j ≤ n := by
  classical
  let := Fintype.ofFinite ι
  by_contra! h
  obtain ⟨m, i, q, hm, hi, hq, he⟩ :=
    leading_pivot B.w (B.b.repr x) n ⟨j, hj, h⟩
  let z := ∑ j, q j • B.b j
  have hp : IsUnit (B.b.repr z i) := by
    change IsUnit (B.b.coord i z)
    simpa [z, map_sum, map_smul, Module.Basis.repr_self, smul_apply,
      Finsupp.single_apply] using hq
  have hs := B.mem_of_bound (fun j ↦ B.b.repr x j - X ^ (m - B.w i) * q j) (m - 1) he
  simp only [sub_smul, Finset.sum_sub_distrib, B.b.sum_repr, mul_smul, ← Finset.smul_sum] at hs
  apply B.no_pivot (Nat.zero_lt_of_lt hm) hi _ hp
  exact (P.sections (m - 1)).sub_mem_iff_right (P.sections_mono (by omega) hx) |>.mp hs

end AffinePair

end Algebra.CurveCovers
