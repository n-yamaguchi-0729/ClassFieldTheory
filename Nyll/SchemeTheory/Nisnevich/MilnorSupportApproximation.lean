/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDepth

/-! # Multiplicative approximation and the Steinberg relation

An approximation of one entry of a Steinberg pair gives one of its
complement if their ratio is integral. Over a valuation ring one of
the two orientations always works.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function IsLocalRing

namespace DVR

variable {R : Type u} [CommRing R] (F : Type u) [Field F] [Algebra R F]
    (I : Ideal R) {n : ℕ}

/-- The subgroup of fractional units of the form `1 + i`, with `i ∈ I`. -/
def principal (I : Ideal R) : Subgroup Fˣ :=
  ((Units.map (Ideal.Quotient.mk I).toMonoidHom).ker).map (unitInField R F)

theorem mem_principal (x : Fˣ) :
    x ∈ principal F I ↔ ∃ a : Rˣ, (a : R) - 1 ∈ I ∧ algebraMap R F (a : R) = (x : F) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, (reduce_unit_eq_one_iff I a).mp ha, rfl⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨a, (reduce_unit_eq_one_iff I a).mpr ha, Units.ext he⟩

theorem principal_mono : Monotone (fun J : Ideal R => principal F J) := by
  intro J J' h x hx
  obtain ⟨a, ha, he⟩ := (mem_principal _ _ x).mp hx
  exact (mem_principal _ _ x).mpr ⟨a, h ha, he⟩

section Symbol

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R F] (hI : I ≠ ⊤)

local notation "q" => QuotientAddGroup.mk' (fractionCongruence F I n)

include hI in
theorem quotient_symbol_update (a : Fin n → Fˣ) (i : Fin n) (x : Fˣ)
    (h : x / a i ∈ principal F (maximalIdeal R * I)) :
    q (symbol (update a i x)) = q (symbol a) := by
  obtain ⟨u, hu, he⟩ := (mem_principal _ _ _).mp h
  have hz := quotient_symbol_principal F I hI (update a i (x / a i)) i u hu
    (by rw [update_self]; exact Units.ext he.symm)
  rw [← div_mul_cancel x (a i), symbol_mul, map_add, hz, zero_add, update_eq_self]

include hI in
theorem quotient_symbol_eq (a b : Fin n → Fˣ)
    (h : ∀ i, a i / b i ∈ principal F (maximalIdeal R * I)) :
    q (symbol a) = q (symbol b) := by
  suffices ∀ s : Finset (Fin n), ∀ c : Fin n → Fˣ,
      (∀ i, c i / b i ∈ principal F (maximalIdeal R * I)) →
      (∀ i ∉ s, c i = b i) → q (symbol c) = q (symbol b) from
    this Finset.univ a h (fun i hi => (hi (Finset.mem_univ i)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro c _ he
    rw [show c = b from funext fun i => he i (Finset.notMem_empty i)]
  | @insert i s _ ih =>
    intro c hc he
    have hi : b i / c i ∈ principal F (maximalIdeal R * I) := by
      rw [← inv_div]
      exact (principal F _).inv_mem (hc i)
    refine (quotient_symbol_update F I hI c i (b i) hi).symm.trans
      (ih (update c i (b i)) ?_ ?_)
    · intro j
      by_cases e : j = i
      · subst j
        rw [update_self, div_self']
        exact (principal _ _).one_mem
      rw [update_of_ne e]
      exact hc j
    intro j hj
    by_cases e : j = i
    · subst j
      exact update_self _ _ _
    rw [update_of_ne e]
    exact he j (fun hmem => (Finset.mem_insert.mp hmem).elim e hj)

end Symbol

section Pair

variable {E : Type u} [Field E] {F : Type u} [Field F]
    {S : Type u} [CommRing S] [IsLocalRing S] [Algebra S E] (J : Ideal S)
    (g : F →+* E)

local notation "G" => Units.map g.toMonoidHom

/-- Closeness measured by a multiplicative congruence. -/
def Approx (x : Eˣ) (a : Fˣ) : Prop := x / G a ∈ principal E J

variable (hJ : J ≠ ⊤)

include hJ in
theorem exists_approx_complement (x y : Eˣ) (hxy : (x : E) + y = 1)
    (s : S) (hs : algebraMap S E s = (x : E) / y)
    (a : Fˣ) (ha : Approx J g x a) :
    ∃ b : Fˣ, (a : F) + b = 1 ∧ Approx J g y b := by
  have hax : G a / x ∈ principal E J := by
    rw [← inv_div]
    exact (principal E J).inv_mem ha
  obtain ⟨u, hu, he⟩ := (mem_principal _ _ _).mp hax
  let v := 1 + s * (1 - (u : S))
  have hv : v - 1 ∈ J := by
    rw [show v - 1 = s * (1 - (u : S)) from add_sub_cancel_left _ _]
    exact J.mul_mem_left s (by rwa [← neg_sub, Ideal.neg_mem_iff])
  have hw : IsUnit v := isUnit_of_mem_nonunits_one_sub_self _
    (show 1 - v ∈ maximalIdeal S by rw [← neg_sub]; exact le_maximalIdeal hJ (J.neg_mem hv))
  have he' : algebraMap S E v * (y : E) = g (1 - (a : F)) := by
    unfold v
    rw [map_add, map_one, map_mul, map_sub, map_one, hs, he, Units.val_div_eq_div_val,
      map_sub, map_one]
    change (1 + (x : E) / y * (1 - g (a : F) / (x : E))) * y = 1 - g (a : F)
    rw [add_mul, mul_right_comm _ _ (y : E), div_mul_cancel₀ _ y.ne_zero, one_mul,
      mul_sub, mul_one, mul_div_cancel₀ _ x.ne_zero, ← add_sub_assoc, add_comm (y : E), hxy]
  have hb : 1 - (a : F) ≠ 0 := by
    intro h
    have hn := mul_ne_zero (hw.map (algebraMap S E)).ne_zero y.ne_zero
    exact hn (he'.trans ((congrArg g h).trans (map_zero _)))
  let b := Units.mk0 (1 - (a : F)) hb
  refine ⟨b, add_sub_cancel _ _, ?_⟩
  unfold Approx
  rw [← inv_div]
  apply (principal E J).inv_mem
  refine (mem_principal _ _ _).mpr ⟨hw.unit, hv, ?_⟩
  rw [Units.val_div_eq_div_val]
  exact (eq_div_iff y.ne_zero).mpr he'

end Pair

end DVR

end AlgebraicGeometry.RingMilnor
