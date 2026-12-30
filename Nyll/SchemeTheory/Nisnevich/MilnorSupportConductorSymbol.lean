/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportConductor

/-! # Replacing a nonunit entry in a deep symbol

The Steinberg relation for `t` and `t c` replaces the pair `{x,t}`
when `1 - x = t s`. The resulting entries are units and the new deep
entry differs from one by `(1 - t) s`. This argument applies even to
local domains that are not normal.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function IsLocalRing

open DVR

variable {R : Type u} [CommRing R] {F : Type u} [Field F] {n : ℕ}

theorem prepend_factor (x t b c : Fˣ) (ht : (t : F) + b = 1)
    (hc : (t : F) * c + (x : F) * b = 1) (a : K F n) :
    prepend x (prepend t a) = -prepend (x * b) (prepend c a) := by
  have h : prepend t (prepend (x * b) a) = prepend t (prepend x a) := by
    rw [prepend_mul, map_add, prepend_steinberg t b ht, add_zero]
  have g := prepend_steinberg (t * c) (x * b) hc a
  rw [prepend_mul t c, h] at g
  rw [prepend_anti x t, eq_neg_of_add_eq_zero_left g, neg_neg, prepend_anti c]

variable (I : Ideal R) [Algebra R F]

local notation "U" => unitInField R F

theorem prepend_unit_mem_fractionCongruence (u : Rˣ) {a : K F n}
    (ha : a ∈ fractionCongruence F I n) :
    prepend (U u) a ∈ fractionCongruence F I (n + 1) := by
  obtain ⟨b, hb, rfl⟩ := ha
  let H := (fractionCongruence F I (n + 1)).comap
    ((prepend (U u)).comp (RingMilnor.map (algebraMap R F) n))
  change b ∈ H
  apply (congruence_le_iff I H).mpr _ hb
  intro z i hi
  unfold H
  rw [AddSubgroup.mem_comap, AddMonoidHom.comp_apply, map_symbol]
  exact ⟨symbol (Fin.cons u z), symbol_mem_congruence I _ i.succ (by rwa [Fin.cons_succ]),
    (map_symbol _ _).trans (prepend_unit_symbol F u z).symm⟩

namespace Modification

variable [IsLocalRing R] (hI : I ≠ ⊤)

include hI in
theorem unit_one_sub (r : R) (hr : r ∈ I) : IsUnit (1 - r) :=
  isUnit_of_mem_nonunits_one_sub_self _ (by
    rw [sub_sub_cancel]
    exact le_maximalIdeal hI hr)

include hI in
theorem prepend_factor_mem (x t : Fˣ) (r s : R) (hr : r ∈ I) (hs : s ∈ I)
    (ht : (t : F) = algebraMap R F r) (hx : 1 - (x : F) = algebraMap R F (r * s))
    (a : K F n) (h : ∀ c : Rˣ, (c : R) - 1 = (1 - r) * s →
      prepend (U c) a ∈ fractionCongruence F I (n + 1)) :
    prepend x (prepend t a) ∈ fractionCongruence F I (n + 2) := by
  let b := (unit_one_sub I hI r hr).unit
  let u := (unit_one_sub I hI (r * s) (I.mul_mem_left r hs)).unit
  let c := (unit_one_sub I hI (-((1 - r) * s)) (I.neg_mem (I.mul_mem_left _ hs))).unit
  have hb : (b : R) = 1 - r := rfl
  have hu : U u = x := by
    apply Units.ext
    change algebraMap R F (1 - r * s) = (x : F)
    rw [map_sub, map_one, ← hx, sub_sub_cancel]
  have hc : (c : R) - 1 = (1 - r) * s := by
    change 1 - -((1 - r) * s) - 1 = (1 - r) * s
    rw [sub_neg_eq_add, add_sub_cancel_left]
  have e₁ : (t : F) + U b = 1 := by
    change (t : F) + algebraMap R F (1 - r) = 1
    rw [ht, map_sub, map_one, add_sub_cancel]
  have e₂ : (t : F) * U c + (x : F) * U b = 1 := by
    rw [ht, ← hu]
    change algebraMap R F r * algebraMap R F (c : R) +
      algebraMap R F (1 - r * s) * algebraMap R F (b : R) = 1
    rw [← map_mul, ← map_mul, ← map_add, hb, sub_eq_iff_eq_add.mp hc]
    rw [show r * ((1 - r) * s + 1) + (1 - r * s) * (1 - r) = 1 by ring, map_one]
  rw [prepend_factor x t _ _ e₁ e₂, ← hu, ← map_mul]
  exact (fractionCongruence F I _).neg_mem (prepend_unit_mem_fractionCongruence I _ (h c hc))

end Modification

end AlgebraicGeometry.RingMilnor
