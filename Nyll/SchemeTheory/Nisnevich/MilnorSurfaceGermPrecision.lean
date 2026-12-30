/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePointed

/-! # Finite precision for rational functions on a possibly singular branch -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] (J : Ideal R) (p : HeightOnePrime R)

/-- An ambient unit congruent to one induces a principal unit on the branch. -/
theorem germ_mem_branchPrincipal {x : R} (hx : IsUnit x) (he : x - 1 ∈ J) :
    germ p x (Ideal.notMem_of_isUnit _ hx) ∈ branchPrincipal J p := by
  let π := Ideal.Quotient.mk p.val.asIdeal
  apply (DVR.mem_principal (Kappa p) (J.map π) _).mpr
  refine ⟨Units.map π.toMonoidHom hx.unit, ?_, ?_⟩
  · change π (hx.unit : R) - 1 ∈ J.map π
    rw [hx.unit_spec]
    simpa only [map_sub, map_one] using Ideal.mem_map_of_mem π he
  · change algebraMap R (Kappa p) (hx.unit : R) = algebraMap R (Kappa p) x
    rw [hx.unit_spec]

variable [IsLocalRing R] [IsNoetherianRing R] (hdim : ringKrullDim R = 2)

include hdim in
theorem exists_pow_le_branch_sup (hp : ¬ J ≤ p.val.asIdeal) :
    ∃ n : ℕ, maximalIdeal R ^ n ≤ p.val.asIdeal ⊔ J := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (IsNoetherian.noetherian _)
  rw [Ideal.radical_eq_sInf, le_sInf_iff]
  rintro q ⟨hle, hq⟩
  have e : p.val.asIdeal < q := (le_sup_left.trans hle).lt_of_not_ge
    (fun h => hp (le_sup_right.trans (hle.trans h)))
  by_contra h
  have ht := Ideal.height_strict_mono_of_isPrime_of_isPrime e
  have hu := Ideal.height_strict_mono_of_isPrime_of_isPrime
    ((le_maximalIdeal_of_isPrime q).lt_of_not_ge h)
  have hm : (maximalIdeal R).height = 2 :=
    WithBot.coe_injective (maximalIdeal_height_eq_ringKrullDim.trans hdim)
  rw [hm, ← one_add_one_eq_two] at hu
  rw [p.property] at ht
  exact ht.not_ge ((ENat.lt_add_one_iff (by decide)).mp hu)

include hdim in
/-- At each nonzero rational numerator, a finite jet determines its class
modulo the given branch congruence. Neither regularity nor normalization of
the branch is required. -/
theorem exists_germ_precision (hp : ¬ J ≤ p.val.asIdeal) (x : R) (hx : x ∉ p.val.asIdeal) :
    ∃ n : ℕ, ∀ y : R, y - x ∈ maximalIdeal R ^ n →
      ∃ hy : y ∉ p.val.asIdeal, germ p y hy - germ p x hx ∈ branchPrincipal J p := by
  have hm : ¬ maximalIdeal R ≤ p.val.asIdeal := by
    intro h
    have he := (le_maximalIdeal_of_isPrime _).antisymm h
    have ht := p.property
    rw [he, ← WithBot.coe_inj, maximalIdeal_height_eq_ringKrullDim, hdim] at ht
    exact (by decide : (2 : WithBot ℕ∞) ≠ ↑(1 : ℕ∞)) ht
  have hd : ¬ Ideal.span {x} * (maximalIdeal R * J) ≤ p.val.asIdeal := by
    rw [p.val.isPrime.mul_le, p.val.isPrime.mul_le, Ideal.span_singleton_le_iff_mem]
    exact not_or_intro hx (not_or_intro hm hp)
  obtain ⟨n, hn⟩ := exists_pow_le_branch_sup _ p hdim hd
  refine ⟨n, fun y hy => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hn hy)
  obtain ⟨t, ht, rfl⟩ := Ideal.mem_span_singleton_mul.mp hb
  have hu : IsUnit (1 + t) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_add, map_one, (residue_eq_zero_iff _).mpr (Ideal.mul_le_left ht), add_zero]
    exact one_ne_zero
  have hm' : x * (1 + t) ∉ p.val.asIdeal :=
    p.val.isPrime.mul_notMem hx (Ideal.notMem_of_isUnit _ hu)
  have hd' : y - x * (1 + t) ∈ p.val.asIdeal := by
    rw [mul_add, mul_one, ← sub_sub, ← hab, add_sub_cancel_right]
    exact ha
  have hy' : y ∉ p.val.asIdeal := fun h =>
    hm' (by simpa only [sub_sub_cancel] using p.val.asIdeal.sub_mem h hd')
  refine ⟨hy', ?_⟩
  rw [germ_congr p hy' hm' hd', germ_mul p hx (Ideal.notMem_of_isUnit _ hu) hm',
    add_sub_cancel_left]
  exact germ_mem_branchPrincipal J p hu (by rw [add_sub_cancel_left]; exact Ideal.mul_le_right ht)

end AlgebraicGeometry.RingMilnor.Surface
