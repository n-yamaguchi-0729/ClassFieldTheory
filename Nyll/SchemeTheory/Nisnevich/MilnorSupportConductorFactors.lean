/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportConductorBound
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-! # A common conductor level for a semilocal normalization

The single divisor used in the conductor step may be any common
multiple of the irreducible elements. This permits simultaneous control
on several branches of a singular point.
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

variable [IsDomain S] [WfDvdMonoid S] [IsFractionRing S F]

theorem mem_of_irreducible_divisors (H : Subgroup Fˣ) {π : S}
    (hπ : ∀ y : S, Irreducible y → y ∣ π)
    (ht : ∀ y : S, y ∣ π → ∀ t : Fˣ, (t : F) = algebraMap S F y → t ∈ H)
    (x : Fˣ) : x ∈ H := by
  have ne (a : S) (ha : a ≠ 0) : algebraMap S F a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S F)).mpr ha
  have h (a : S) : ∀ t : Fˣ, (t : F) = algebraMap S F a → t ∈ H := by
    induction a using WfDvdMonoid.induction_on_irreducible with
    | zero => exact fun t e => (t.ne_zero (e.trans (map_zero _))).elim
    | unit a ha => exact ht a ha.dvd
    | mul a i ha hi ih =>
      intro t e
      let u := Units.mk0 (algebraMap S F i) (ne i hi.ne_zero)
      let v := Units.mk0 (algebraMap S F a) (ne a ha)
      rw [show t = u * v from Units.ext (e.trans (map_mul _ _ _))]
      exact H.mul_mem (ht i (hπ i hi) u rfl) (ih v rfl)
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective S (x : F)
  have ha : a ≠ 0 := by
    intro e
    apply x.ne_zero
    rw [← he, e, map_zero, zero_div]
  let u := Units.mk0 (algebraMap S F a) (ne a ha)
  let v := Units.mk0 (algebraMap S F b) (ne b (nonZeroDivisors.ne_zero hb))
  rw [show x = u / v from Units.ext (by rw [Units.val_div_eq_div_val]; exact he.symm)]
  exact H.div_mem (h a u rfl) (h b v rfl)

/-- The admissible next entries for a fixed first entry and fixed tail. -/
def nextEntries (x : Fˣ) (a : K F n) : Subgroup Fˣ where
  carrier := {y | prepend x (prepend y a) ∈ fractionCongruence F I (n + 2)}
  one_mem' := by
    rw [Set.mem_ofPred, prepend_one, map_zero]
    exact (fractionCongruence F I _).zero_mem
  mul_mem' := by
    intro t u ht hu
    rw [Set.mem_ofPred, prepend_mul, map_add]
    exact (fractionCongruence F I _).add_mem ht hu
  inv_mem' := by
    intro t ht
    rw [Set.mem_ofPred, ← zpow_neg_one t, prepend_zpow, map_zsmul]
    exact (fractionCongruence F I _).zsmul_mem ht _

variable [IsLocalRing R] [Algebra R S] [IsScalarTower R S F]
    (hI : I ≠ ⊤) {c : R} (hc : CarriesInto S I c)

local notation "f" => algebraMap R S

variable (hc0 : algebraMap R S c ≠ 0) {π : S} (hπ : ∀ y : S, Irreducible y → y ∣ π)

include hI hc hc0 hπ in
theorem symbolControl_common_level (n : ℕ) :
    SymbolControl F I n (f c * (f c ^ 2 * π) ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    exact symbolControl_zero F I hI hc
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ (f c ^ 2 * π)]
    intro x hx a
    rw [← Fin.cons_self_tail a, ← prepend_symbol]
    exact mem_of_irreducible_divisors F (nextEntries F I (V x) (symbol (Fin.tail a))) hπ
      (fun y hy t ht => prepend_divisor F I hI hc hc0 ih π x hx y hy t ht _) _

end Modification

end AlgebraicGeometry.RingMilnor
