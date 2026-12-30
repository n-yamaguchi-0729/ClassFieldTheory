/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.RegularCurveQuotient
public import StacksFrontier.RingTheory.RegularLocalRing.Basic
public import Mathlib.Data.List.OfFn

/-! # Completing the equations of a regular curve to parameters -/

public section

universe u

open IsLocalRing

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {n : ℕ}

omit [IsRegularLocalRing R] in
private theorem ideal_ofFn (x : Fin n → R) :
    Ideal.ofList (List.ofFn x) = Ideal.span (Set.range x) := by
  simp only [Ideal.ofList, List.mem_ofFn', Set.mem_range]
  rfl

/-- Choose all but one regular parameter so as to keep a given
nonzero element nonzero on the resulting curve. -/
theorem exists_curve_parameters (hd : ringKrullDim R = ↑n + 1) (s : R) (hs : s ≠ 0) :
    ∃ (x : Fin n → R) (t : R),
      Ideal.span (Set.range x) ⊔ Ideal.span {t} = maximalIdeal R ∧
      s ∉ Ideal.span (Set.range x) := by
  obtain ⟨A, _, _, _, f, hf, hfs⟩ := exists_dvr_quotient
    (show 0 < ringKrullDim R by rw [hd]; exact_mod_cast Nat.succ_pos n) s hs
  let I := RingHom.ker f
  let e : R ⧸ I ≃+* A := RingHom.quotientKerEquivOfSurjective hf
  obtain ⟨hA, ha⟩ := ((isDiscreteValuationRing_tfae A).out 1 3).mp
    (show ∃ _ : IsDomain A, IsDiscreteValuationRing A from ⟨inferInstance, inferInstance⟩)
  have hI := IsRegularLocalRing.of_ringEquiv e.symm
  obtain ⟨l, hl, hn, c, hcl, hci, hc⟩ :=
    exists_ofList_eq_maximalIdeal_length_eq_spanFinrank_and_ofList_take_eq I hI
  have hl' : l.length = n + 1 := by
    have h := spanFinrank_maximalIdeal (R := R)
    rw [hd, ← hn] at h
    exact_mod_cast h
  rw [ringKrullDim_eq_of_ringEquiv e, ha, add_comm, hd] at hc
  have hcn : c = n := by exact_mod_cast ENat.WithBot.add_one_cancel.mp hc
  subst c
  obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp
    (show (l.drop n).length = 1 by simp only [List.length_drop, hl', add_tsub_cancel_left])
  obtain ⟨x, hx⟩ : ∃ x : Fin n → R, List.ofFn x = l.take n := by
    have hlen : (l.take n).length = n := by
        simp only [List.length_take, hl', le_add_iff_nonneg_right, zero_le, inf_of_le_left]
    suffices ∀ b : List R, b.length = n → ∃ x : Fin n → R, List.ofFn x = b from
      this _ hlen
    rintro b rfl
    exact ⟨_, List.ofFn_get _⟩
  rw [← hx, ideal_ofFn] at hci
  refine ⟨x, t, ?_, by rw [hci]; exact hfs⟩
  rw [← ideal_ofFn, hx, ← Ideal.ofList_singleton,
    ← ht, ← Ideal.ofList_append, List.take_append_drop, hl]

/-- Cutting out a curve by the first parameters of a regular system. -/
theorem dvr_of_curve_parameters (hd : ringKrullDim R = ↑n + 1)
    (x : Fin n → R) (t : R)
    (h : Ideal.span (Set.range x) ⊔ Ideal.span {t} = maximalIdeal R) :
    ∃ _ : IsDomain (R ⧸ Ideal.span (Set.range x)),
      IsDiscreteValuationRing (R ⧸ Ideal.span (Set.range x)) := by
  let l := List.ofFn x ++ [t]
  have hl : Ideal.ofList l = maximalIdeal R := by
    rw [Ideal.ofList_append, ideal_ofFn]
    rw [Ideal.ofList_singleton, h]
  have hn : l.length = (maximalIdeal R).spanFinrank := by
    have he := spanFinrank_maximalIdeal (R := R)
    rw [hd] at he
    simp only [l, List.length_append, List.length_ofFn, List.length_singleton]
    exact_mod_cast he.symm
  have hh : l.take n = List.ofFn x := by
    simp only [List.length_ofFn, List.take_left', l]
  have hr := ((isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay R).1
    l hl hn).2 n (by
        simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil,
          zero_add, le_add_iff_nonneg_right, zero_le, l])
  rw [hh, ideal_ofFn, hd, add_comm (n : WithBot ℕ∞)] at hr
  have hq : ringKrullDim (R ⧸ Ideal.span (Set.range x)) = 1 :=
    ENat.WithBot.add_natCast_cancel.mp hr.2
  exact ((isDiscreteValuationRing_tfae _).out 3 1).mp (And.intro hr.1 hq)

end IsRegularLocalRing
