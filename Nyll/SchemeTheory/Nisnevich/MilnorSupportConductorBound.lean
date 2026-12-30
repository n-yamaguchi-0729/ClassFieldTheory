/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportConductorStep

/-! # Uniform depth of symbols after a finite normalization

Suppose the finite modification is a discrete valuation ring with
uniformizer `π`, and `c S ⊆ I`. The level `c (c² π)^n` controls the
integral congruence over the original, possibly singular, local ring
in degree `n + 1`. In particular arbitrary denominators in the other
positions cause no extra loss of depth.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function IsLocalRing

namespace Modification

open DVR

variable {R S : Type u} [CommRing R] [CommRing S] (F : Type u) [Field F]
    [Algebra R F] [Algebra S F] (I : Ideal R) {n : ℕ} {δ : S}

local notation "U" => unitInField R F
local notation "V" => unitInField S F

variable [IsLocalRing R] [Algebra R S] [IsScalarTower R S F]
    (hI : I ≠ ⊤) {c : R} (hc : CarriesInto S I c)

local notation "f" => algebraMap R S

variable (hc0 : algebraMap R S c ≠ 0) [IsFractionRing S F]

include hI hc hc0 in
theorem prepend_divisor (h : SymbolControl F I n δ) (π : S)
    (x : Sˣ) (hx : f c ^ 2 * π * δ ∣ (x : S) - 1)
    (y : S) (hy : y ∣ π) (t : Fˣ) (ht : (t : F) = algebraMap S F y) (a : Fin n → Fˣ) :
    prepend (V x) (prepend t (symbol a)) ∈ fractionCongruence F I (n + 2) := by
  let C := Units.mk0 (algebraMap S F (f c))
    ((map_ne_zero_iff _ (IsFractionRing.injective S F)).mpr hc0)
  have h₁ := prepend_conductor_divisor F I hI hc h π x hx 1 (one_dvd _) C
    (by rw [mul_one]; rfl) a
  have h₂ := prepend_conductor_divisor F I hI hc h π x hx y hy (C * t)
    (by rw [Units.val_mul, ht, map_mul]; rfl) a
  rw [prepend_mul, map_add] at h₂
  exact ((fractionCongruence F I _).add_mem_cancel_left h₁).mp h₂

variable [IsDomain S] [IsDiscreteValuationRing S] {π : S} (hπ : Irreducible π)

include hI hc hc0 hπ in
theorem symbolControl_succ (h : SymbolControl F I n δ) :
    SymbolControl F I (n + 1) (f c ^ 2 * π * δ) := by
  intro x hx a
  rw [← Fin.cons_self_tail a, ← prepend_symbol, ← unitPart_mul_pow F hπ (a 0),
    prepend_mul, prepend_zpow, map_add, map_zsmul]
  let u := unitPart F hπ (a 0)
  apply (fractionCongruence F I _).add_mem
  · exact prepend_divisor F I hI hc hc0 h π x hx u (u.isUnit.dvd) _ rfl _
  exact (fractionCongruence F I _).zsmul_mem
    (prepend_divisor F I hI hc hc0 h π x hx π (dvd_refl _) (uniformizer F hπ) rfl _) _

include hI hc hc0 hπ in
theorem symbolControl_level (n : ℕ) :
    SymbolControl F I n (f c * (f c ^ 2 * π) ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    exact symbolControl_zero F I hI hc
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ (f c ^ 2 * π)]
    exact symbolControl_succ F I hI hc hc0 hπ ih

end Modification

end AlgebraicGeometry.RingMilnor
