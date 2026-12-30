/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Denominators at the centre of a section over a Dedekind domain -/

@[expose] public section

universe u v w

namespace Ideal

variable {S : Type u} [CommRing S] [IsDedekindDomain S]
    {T : Type v} [CommRing T] {E : Type w} [Field E] [Algebra S E] [IsFractionRing S E]

omit [IsDedekindDomain S] in
private theorem clear_local_divisor [IsDomain S] (v : Ideal S) [v.IsPrime] {a b : S}
    (h : algebraMap S (Localization.AtPrime v) a ∣ algebraMap S (Localization.AtPrime v) b) :
    ∃ c ∉ v, ∃ d : S, b * c = a * d := by
  let B := Localization.AtPrime v
  obtain ⟨x, hx⟩ := h
  obtain ⟨⟨d, c⟩, he⟩ := IsLocalization.surj v.primeCompl x
  refine ⟨c, c.property, d, IsLocalization.injective B v.primeCompl_le_nonZeroDivisors ?_⟩
  rw [map_mul, map_mul, hx, mul_assoc, he]

variable (i : S →+* T) (g : T →+* E) (hi : ∀ a : S, g (i a) = algebraMap S E a)
    (m : Ideal T) [m.IsPrime] (hm : RingHom.ker g ≤ m)

include hi hm in
/-- An element of the image of a section has a denominator outside
each prime on its graph. This works one centre at a time, allowing
different denominators at different branches. -/
theorem exists_denominator_at_section (t : T) :
    ∃ b : S, i b ∉ m ∧ ∃ a : S, g t * algebraMap S E b = algebraMap S E a := by
  obtain ⟨⟨x, y⟩, he⟩ := IsLocalization.surj (nonZeroDivisors S) (g t)
  have hy : algebraMap S E y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp y.property)
  let v := m.comap i
  by_cases hv : v = ⊥
  · refine ⟨y, ?_, x, he⟩
    change (y : S) ∉ v
    rw [hv, Ideal.mem_bot]
    exact mem_nonZeroDivisors_iff_ne_zero.mp y.property
  let B := Localization.AtPrime v
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hv B
  rcases ValuationRing.dvd_total (algebraMap S B y) (algebraMap S B x) with h | h
  · obtain ⟨c, hc, d, hd⟩ := clear_local_divisor v h
    refine ⟨c, hc, d, mul_left_cancel₀ hy ?_⟩
    rw [← mul_assoc, mul_comm _ (g t), he, ← map_mul, hd, map_mul]
  · obtain ⟨c, hc, d, hd⟩ := clear_local_divisor v h
    have e : g t * algebraMap S E d = algebraMap S E c := by
      apply mul_left_cancel₀ hy
      rw [← mul_assoc, mul_comm _ (g t), he, ← map_mul, ← hd, map_mul]
    refine ⟨d, fun hdm => hc ?_, c, e⟩
    have hker : i c - t * i d ∈ RingHom.ker g := by
      rw [RingHom.mem_ker, map_sub, map_mul, hi, hi, e, sub_self]
    change i c ∈ m
    exact (sub_add_cancel (i c) (t * i d)) ▸ m.add_mem (hm hker) (m.mul_mem_left t hdm)

end Ideal
