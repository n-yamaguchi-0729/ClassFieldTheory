/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceConductor

/-! # Additive conductor loss on a discrete valuation ring

The precision for descending principal units is the length of the induced
modulus plus the length of the conductor. Under powers of the modulus only
the first summand varies. -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing IsDiscreteValuationRing

namespace AlgebraicGeometry.RingMilnor.Modification

open DVR

variable {S : Type u} [CommRing S]

/-- The exponent of a nonzero ideal on a discrete valuation ring. -/
def idealDepth (I : Ideal S) : ℕ := (Order.coheight I).toNat

variable [IsDomain S] [IsDiscreteValuationRing S]

theorem idealDepth_maximalIdeal_pow (n : ℕ) :
    idealDepth (maximalIdeal S ^ n) = n := by
  rw [idealDepth, coheight_pow_maximalIdeal, ENat.toNat_natCast]

theorem pow_idealDepth {I : Ideal S} (h : I ≠ ⊥) :
    maximalIdeal S ^ idealDepth I = I := by
  obtain ⟨π, hπ⟩ := exists_irreducible S
  obtain ⟨n, hn⟩ := ideal_eq_span_pow_irreducible h hπ
  rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq] at hn
  rw [hn, idealDepth_maximalIdeal_pow]

theorem idealDepth_eq_length {I : Ideal S} (h : I ≠ ⊥) :
    (idealDepth I : ℕ∞) = Module.length S (S ⧸ I) := by
  rw [← pow_idealDepth h, idealDepth_maximalIdeal_pow, length_quotient_pow_maximalIdeal]

theorem idealDepth_pos {I : Ideal S} (h : I ≠ ⊥) (hp : I ≠ ⊤) : 0 < idealDepth I := by
  apply Nat.pos_of_ne_zero
  intro e
  apply hp
  rw [← pow_idealDepth h, e, pow_zero, Ideal.one_eq_top]

theorem idealDepth_pow {I : Ideal S} (h : I ≠ ⊥) (r : ℕ) :
    idealDepth (I ^ r) = idealDepth I * r := by
  rw [← pow_idealDepth h, ← pow_mul, idealDepth_maximalIdeal_pow, idealDepth_maximalIdeal_pow]

variable {A : Type u} [CommRing A] [Algebra A S] (F : Type u) [Field F]
    [Algebra A F] [Algebra S F] [IsScalarTower A S F]

theorem principal_le_extension (I : Ideal A) (hI : I.map (algebraMap A S) ≠ ⊥) :
    principal F I ≤ principal F
      (maximalIdeal S ^ idealDepth (I.map (algebraMap A S))) := by
  rw [pow_idealDepth hI]
  exact principal_le_map S F I

theorem principal_pow_le [IsLocalHom (algebraMap A S)] (I : Ideal A)
    (hI : I.map (algebraMap A S) ≠ ⊥) (hc : conductorIdeal A S ≠ ⊥)
    {n : ℕ} (hn : idealDepth (conductorIdeal A S) + idealDepth (I.map (algebraMap A S)) ≤ n) :
    principal F (maximalIdeal S ^ n) ≤ principal F I := by
  refine (principal_mono F (Ideal.pow_le_pow_right (I := maximalIdeal S) hn)).trans ?_
  rw [pow_add, pow_idealDepth hI, pow_idealDepth hc]
  exact principal_conductor_mul_le S F I

end AlgebraicGeometry.RingMilnor.Modification
