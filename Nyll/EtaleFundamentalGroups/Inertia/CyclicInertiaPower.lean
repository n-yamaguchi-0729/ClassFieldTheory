/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.GroupTheory.Index

/-! # Bounded characters of a finite group with cyclic tame quotient -/

public section

namespace EtaleFundamentalGroups.Inertia

/-- If the order of an element in the cyclic quotient divides a factor
of the inertia order complementary to n, all characters of exponent n
kill it, provided that the kernel has order relatively prime to n. -/
theorem cyclic_quotient_character_eq_one {I C D : Type*} [Group I] [Finite I]
    [Group C] [Finite C] [IsCyclic C] [Group D]
    (f : I →* C) (hf : Function.Surjective f) {n m : ℕ} (hc : n.Coprime (Nat.card f.ker))
    (hm : n * m ∣ Nat.card I) (χ : I →* D) (hχ : ∀ x, χ x ^ n = 1)
    (σ : I) (hσ : f σ ^ m = 1) : χ σ = 1 := by
  have hker {x : I} (hx : x ∈ f.ker) : χ x = 1 := by
    have h : χ x ^ Nat.card f.ker = 1 := by
      rw [← map_pow]
      have he := congrArg Subtype.val (show (⟨x, hx⟩ : f.ker) ^ Nat.card f.ker = 1 from
        pow_card_eq_one')
      exact (congrArg χ he).trans (map_one χ)
    have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (hχ x)) (orderOf_dvd_of_pow_eq_one h)
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ hd))
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  obtain ⟨a, ha⟩ := hf g
  obtain ⟨k, hk⟩ : ∃ k : ℕ, g ^ k = f σ := mem_powers_iff_mem_zpowers.mpr (hg _)
  have hdiv : Nat.card C ∣ k * m := by
    rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
    exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hk, hσ])
  have hpos : 0 < m := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero, zero_dvd_iff] at hm
    exact Nat.card_pos.ne' hm
  have hnk : n ∣ k := by
    apply hc.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_right hpos
    rw [Nat.mul_assoc]
    exact hm.trans ((Subgroup.card_ker_mul_card_of_surjective hf) ▸
      Nat.mul_dvd_mul_left (Nat.card f.ker) hdiv)
  have he : σ * (a ^ k)⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, ha, hk, mul_inv_cancel]
  have hh := hker he
  have hh' := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (hχ a)).trans hnk)
  rw [map_mul, map_inv, map_pow, hh', inv_one,
    mul_one] at hh
  exact hh

end EtaleFundamentalGroups.Inertia
