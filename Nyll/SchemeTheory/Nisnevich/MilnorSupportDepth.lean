/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTameExact

/-! # Depth of the integral congruence subgroup in the fraction field

Over a DVR and for a proper ideal `I`, the image of the integral
congruence subgroup contains every symbol with one entry in
`1 + m I`. All other entries may be arbitrary fractions. This estimate
costs one step of the filtration and does not require the residue field
to have more than two elements.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function IsLocalRing

variable {R : Type u} [CommRing R] (F : Type u) [Field F] [Algebra R F]
    (I : Ideal R) {n : ℕ}

/-- The image in the fraction field of the Milnor congruence subgroup. -/
def fractionCongruence (n : ℕ) : AddSubgroup (K F n) :=
  (congruence I n).map (RingMilnor.map (algebraMap R F) n)

theorem map_mem_fractionCongruence {a : K R n} (ha : a ∈ congruence I n) :
    RingMilnor.map (algebraMap R F) n a ∈ fractionCongruence F I n := ⟨a, ha, rfl⟩

theorem fractionCongruence_mono (n : ℕ) :
    Monotone (fun J : Ideal R => fractionCongruence F J n) :=
  fun _ _ h => AddSubgroup.map_mono (congruence_mono n h)

namespace DVR

open IsDiscreteValuationRing

local notation "U" => unitInField R F
local notation "q" => QuotientAddGroup.mk' (fractionCongruence F I _)

theorem quotient_symbol_units (a : Fin n → Rˣ) (i : Fin n)
    (hi : (a i : R) - 1 ∈ I) : q (symbol (U ∘ a)) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact ⟨symbol a, symbol_mem_congruence I a i hi, map_symbol _ _⟩

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R F]
    {π : R} (hπ : Irreducible π)

local notation "P" => uniformizer F hπ

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem quotient_symbol_factor (a : Fin n → Rˣ) (i : Fin n)
    (s : Rˣ) (hs : 1 - (a i : R) = π * s) (hsI : (s : R) - 1 ∈ I) :
    q (prepend P (symbol (U ∘ a))) = 0 := by
  have h : prepend (P * U s) (symbol (U ∘ a)) = 0 := by
    rw [prepend_symbol]
    apply symbol_steinberg _ 0 i.succ (Fin.succ_ne_zero _).symm
    rw [Fin.cons_zero, Fin.cons_succ, Units.val_mul]
    change algebraMap R F π * algebraMap R F (s : R) + algebraMap R F (a i : R) = 1
    rw [← map_mul, ← map_add, ← hs, sub_add_cancel, map_one]
  rw [prepend_mul, prepend_unit_symbol] at h
  rw [eq_neg_of_add_eq_zero_left h, map_neg, quotient_symbol_units F I _ 0
    (by rwa [Fin.cons_zero]), neg_zero]

variable (hI : I ≠ ⊤)

include hI in
theorem quotient_symbol_uniformizer (a : Fin n → Rˣ) (i : Fin n)
    (hi : (a i : R) - 1 ∈ maximalIdeal R * I) :
    q (prepend P (symbol (U ∘ a))) = 0 := by
  have hh : 1 - (a i : R) ∈ maximalIdeal R * I := by
    simpa only [neg_sub] using (maximalIdeal R * I).neg_mem hi
  rw [(irreducible_iff_uniformizer _).mp hπ, Ideal.mem_span_singleton_mul] at hh
  obtain ⟨s, hsI, hs⟩ := hh
  have hb : IsUnit (1 - π) := isUnit_of_mem_nonunits_one_sub_self _ (by
    rw [sub_sub_cancel]
    exact hπ.not_isUnit)
  have hs' : s + (a i : R) - 1 ∈ I := by
    rw [add_sub_assoc]
    exact I.add_mem hsI (Ideal.mul_le_right hi)
  have hc : IsUnit (s + (a i : R)) := isUnit_of_mem_nonunits_one_sub_self _
    (show 1 - (s + (a i : R)) ∈ maximalIdeal R by
      rw [← neg_sub]
      exact le_maximalIdeal hI (I.neg_mem hs'))
  let b := hb.unit
  have h₁ := quotient_symbol_factor F I hπ (update a i b) i 1 (by
    rw [update_self]
    change 1 - (1 - π) = π * 1
    rw [sub_sub_cancel, mul_one]) (by rw [Units.val_one, sub_self]; exact I.zero_mem)
  have h₂ := quotient_symbol_factor F I hπ (update a i (a i * b)) i hc.unit (by
    rw [update_self, Units.val_mul]
    change 1 - (a i : R) * (1 - π) = π * (s + (a i : R))
    rw [mul_sub, mul_one, sub_sub_eq_add_sub, ← sub_add_eq_add_sub, mul_add, hs, mul_comm π])
    hs'
  rw [comp_update, map_mul, symbol_mul, ← comp_update, update_eq_self, ← comp_update,
    map_add, map_add, h₁, add_zero] at h₂
  exact h₂

include hI in
theorem quotient_prepend_principal (u : Rˣ) (hu : (u : R) - 1 ∈ maximalIdeal R * I)
    (a : Fin n → Fˣ) : q (prepend (U u) (symbol a)) = 0 := by
  have h₁ : ∀ {m : ℕ} (b : Fin m → Rˣ), q (prepend (U u) (symbol (U ∘ b))) = 0 := by
    intro m b
    rw [prepend_unit_symbol]
    exact quotient_symbol_units F I _ 0 (by rw [Fin.cons_zero]; exact Ideal.mul_le_right hu)
  cases n with
  | zero =>
    rw [show a = U ∘ (fun _ => (1 : Rˣ)) from funext fun i => Fin.elim0 i]
    exact h₁ _
  | succ m =>
    obtain ⟨π, hπ⟩ := exists_irreducible R
    have he : (QuotientAddGroup.mk' (fractionCongruence F I (m + 2))).comp
        (prepend (U u)) = 0 := by
      apply hom_ext_units_uniformizer F hπ
      · exact h₁
      · intro b
        rw [AddMonoidHom.comp_apply, prepend_anti, map_neg, prepend_unit_symbol,
          quotient_symbol_uniformizer F I hπ hI _ 0 (by rwa [Fin.cons_zero]), neg_zero]
        rfl
    exact DFunLike.congr_fun he (symbol a)

include hI in
/-- In any slot, multiplying by a unit congruent to one modulo `m I`
does not change a fraction symbol modulo the integral `I`-congruence. -/
theorem quotient_symbol_principal (a : Fin n → Fˣ) (i : Fin n) (u : Rˣ)
    (hu : (u : R) - 1 ∈ maximalIdeal R * I) (hi : a i = U u) :
    q (symbol a) = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have h₀ : ∀ b : Fin (m + 1) → Fˣ, b 0 = U u → q (symbol b) = 0 := by
      intro b hb
      rw [← Fin.cons_self_tail b, ← prepend_symbol, hb, quotient_prepend_principal F I hI u hu]
    by_cases e : i = 0
    · exact h₀ a (e ▸ hi)
    have he := h₀ (update (update a i (a 0)) 0 (a i)) (by rwa [update_self])
    rwa [symbol_swap a i 0 e, map_neg, neg_eq_zero] at he

end DVR

end AlgebraicGeometry.RingMilnor
