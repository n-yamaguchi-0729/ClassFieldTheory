/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportConductorBound
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportApproximation

/-! # Comparison with the filtration on a finite local normalization

The congruence filtration from the singular local ring absorbs the
filtration defined by a uniformizer of the normalization. The estimate
holds for a principal unit in any slot, with arbitrary other entries.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function IsLocalRing

namespace Modification

open DVR IsDiscreteValuationRing

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    (S : Type u) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    [Algebra S F] [IsFractionRing S F] [Algebra R S] [IsScalarTower R S F] [Module.Finite R S]
    (I : Ideal R) (hI : I ≠ ⊥) (hp : I ≠ ⊤)

local notation "f" => algebraMap R S
local notation "V" => unitInField S F

include hI hp in
theorem exists_symbol_bound (n : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : Sˣ, (x : S) - 1 ∈ maximalIdeal S ^ N →
      ∀ a : Fin n → Fˣ, prepend (V x) (symbol a) ∈ fractionCongruence F I (n + 1) := by
  obtain ⟨c, hc0, hc⟩ := exists_conductor_inside S F I hI
  have hc' : f c ≠ 0 := by
    intro he
    apply hc0
    apply IsFractionRing.injective R F
    rw [IsScalarTower.algebraMap_apply R S F c, he, map_zero, map_zero]
  obtain ⟨π, hπ⟩ := exists_irreducible S
  let δ := f c * (f c ^ 2 * π) ^ n
  have hδ : δ ≠ 0 :=
    mul_ne_zero hc' (pow_ne_zero n (mul_ne_zero (pow_ne_zero _ hc') hπ.ne_zero))
  obtain ⟨k, hk⟩ := ideal_eq_span_pow_irreducible
    (show Ideal.span {δ} ≠ ⊥ by rwa [Ne, Ideal.span_singleton_eq_bot]) hπ
  refine ⟨k + 1, Nat.succ_pos _, fun x hx => ?_⟩
  have hu : (x : S) - 1 ∈ maximalIdeal S ^ k := Ideal.pow_le_pow_right k.le_succ hx
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, ← hk, Ideal.mem_span_singleton] at hu
  exact symbolControl_level F I hp hc hc' hπ n x hu

include hI hp in
theorem exists_principal_bound (d : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (a : Fin d → Fˣ) (i : Fin d),
      a i ∈ principal F (maximalIdeal S ^ N) → symbol a ∈ fractionCongruence F I d := by
  cases d with
  | zero => exact ⟨1, zero_lt_one, fun _ i => Fin.elim0 i⟩
  | succ n =>
    obtain ⟨N, hN, h⟩ := exists_symbol_bound S F I hI hp n
    have h₀ : ∀ b : Fin (n + 1) → Fˣ, b 0 ∈ principal F (maximalIdeal S ^ N) →
        symbol b ∈ fractionCongruence F I (n + 1) := by
      rintro b ⟨u, hu, he⟩
      rw [← Fin.cons_self_tail b, ← prepend_symbol, ← he]
      exact h u ((reduce_unit_eq_one_iff _ _).mp hu) _
    refine ⟨N, hN, fun a i hi => ?_⟩
    by_cases e : i = 0
    · exact h₀ a (e ▸ hi)
    have he := h₀ (update (update a i (a 0)) 0 (a i)) (by rwa [update_self])
    rw [symbol_swap a i 0 e] at he
    exact (fractionCongruence F I _).neg_mem_iff.mp he

include hI hp in
theorem exists_fractionCongruence_le (d : ℕ) :
    ∃ N : ℕ, 0 < N ∧ fractionCongruence F (maximalIdeal S ^ N) d ≤
      fractionCongruence F I d := by
  obtain ⟨N, hN, h⟩ := exists_principal_bound S F I hI hp d
  refine ⟨N, hN, ?_⟩
  rw [fractionCongruence, AddSubgroup.map_le_iff_le_comap, congruence_le_iff]
  intro a i hi
  rw [AddSubgroup.mem_comap, map_symbol]
  exact h (V ∘ a) i ⟨a i, (reduce_unit_eq_one_iff _ _).mpr hi, rfl⟩

end Modification

end AlgebraicGeometry.RingMilnor
