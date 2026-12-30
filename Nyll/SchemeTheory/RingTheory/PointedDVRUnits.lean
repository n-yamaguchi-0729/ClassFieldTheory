/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Approximation at a pointed unramified extension of discrete valuation rings

If the maximal ideal extends to the maximal ideal and the residue field
does not grow, then every unit can be matched by a unit downstairs to
any prescribed finite order.
-/

@[expose] public section

noncomputable section

open IsLocalRing IsDiscreteValuationRing

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [IsDiscreteValuationRing A] [IsDiscreteValuationRing B]
    (f : A →+* B) [IsLocalHom f]
    (hm : (maximalIdeal A).map f = maximalIdeal B)
    (hs : Function.Surjective (ResidueField.map f))

omit [IsLocalHom f] in
include hm in
/-- A uniformizer remains a uniformizer in the pointed local extension. -/
theorem irreducible_map_of_maximalIdeal_eq {p : A} (hp : Irreducible p) :
    Irreducible (f p) := by
  rw [irreducible_iff_uniformizer, ← hm, hp.maximalIdeal_eq,
    Ideal.map_span, Set.image_singleton]

include hm hs in
/-- Successively lift the residue of each digit in a uniformizer expansion. -/
theorem exists_sub_map_dvd_pow {p : A} (hp : Irreducible p) (n : ℕ) (b : B) :
    ∃ a : A, f p ^ n ∣ b - f a := by
  induction n generalizing b with
  | zero => exact ⟨0, by rw [pow_zero]; exact one_dvd _⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := hs (residue B b)
    obtain ⟨c, rfl⟩ := residue_surjective x
    rw [ResidueField.map_residue] at hx
    have hd : b - f c ∈ maximalIdeal B := by
      rw [← residue_eq_zero_iff, map_sub, hx, sub_self]
    rw [(irreducible_map_of_maximalIdeal_eq f hm hp).maximalIdeal_eq,
      Ideal.mem_span_singleton] at hd
    obtain ⟨z, hz⟩ := hd
    obtain ⟨a, y, hy⟩ := ih z
    refine ⟨c + p * a, y, ?_⟩
    rw [map_add, map_mul, ← sub_sub, hz, ← mul_sub, hy, pow_succ', mul_assoc]

include hm hs in
/-- Any unit is a lifted unit times a principal unit for the extended ideal. -/
theorem exists_unit_mul_congruent (I : Ideal A) (hI : I ≠ ⊥) (u : Bˣ) :
    ∃ a : Aˣ, ∃ b : Bˣ, (u : B) = f (a : A) * (b : B) ∧ (b : B) - 1 ∈ I.map f := by
  obtain ⟨p, hp⟩ := exists_irreducible A
  obtain ⟨n, hn⟩ := ideal_eq_span_pow_irreducible hI hp
  obtain ⟨a, ha⟩ := exists_sub_map_dvd_pow f hm hs hp (n + 1) u
  have hu : (u : B) - f a ∈ maximalIdeal B := by
    rw [(irreducible_map_of_maximalIdeal_eq f hm hp).maximalIdeal_eq, Ideal.mem_span_singleton]
    exact (dvd_pow_self _ (Nat.succ_ne_zero n)).trans ha
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at hu
  have hf : IsUnit (f a) := (residue_ne_zero_iff_isUnit _).mp
    (hu ▸ (residue_ne_zero_iff_isUnit _).mpr u.isUnit)
  have ha' : IsUnit a := isUnit_of_map_unit f a hf
  have hmem : (u : B) - f a ∈ I.map f := by
    rw [hn, Ideal.map_span, Set.image_singleton, map_pow, Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ (Nat.le_succ n)).trans ha
  refine ⟨ha'.unit, hf.unit⁻¹ * u, ?_, ?_⟩
  · change (u : B) = (hf.unit : B) * (↑hf.unit⁻¹ * (u : B))
    rw [← mul_assoc, Units.mul_inv, one_mul]
  · have he := (I.map f).mul_mem_left (↑hf.unit⁻¹ : B) hmem
    rw [mul_sub, show ↑hf.unit⁻¹ * f a = (1 : B) from hf.unit.inv_mul] at he
    exact he

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
