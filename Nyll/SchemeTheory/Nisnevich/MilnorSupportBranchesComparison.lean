/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportBranches
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportApproxPointed

/-! # Cofinality of congruences under finite normalization

An ideal on the singular local ring gives two filtrations on the same
Milnor group. Taking symbols in the normalization at all branches
simultaneously gives the same filtration up to reindexing by powers.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function IsLocalRing

namespace Modification

section Tower

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S]
    (F : Type u) [Field F] [Algebra R S] [Algebra R F] [Algebra S F] [IsScalarTower R S F]

theorem fractionCongruence_le_map (I : Ideal R) (d : ℕ) :
    fractionCongruence F I d ≤ fractionCongruence F (I.map (algebraMap R S)) d := by
  have h := map_fractionCongruence_le (algebraMap R S) (RingHom.id F)
    (IsScalarTower.algebraMap_apply R S F) I d
  rw [map_id, AddSubgroup.map_id] at h
  exact h

end Tower

open DVR

variable {R : Type u} [CommRing R] [IsLocalRing R]
    (S : Type u) [CommRing S] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S]

local notation "f" => algebraMap R S

variable (F : Type u) [Field F] [Algebra R F] [Algebra S F] [IsScalarTower R S F]
    (I : Ideal R) (hp : I ≠ ⊤)

include hp in
theorem exists_congruence_pow_le_branches (J : Ideal S) (hJ : J ≠ ⊥) (d : ℕ) :
    ∃ N : ℕ, 0 < N ∧ fractionCongruence F (I ^ N) d ≤ fractionCongruence F J d := by
  obtain ⟨N, hN, h⟩ := exists_pow_map_le S I hp J hJ
  refine ⟨N, hN, (fractionCongruence_le_map S F _ _).trans (fractionCongruence_mono F d ?_)⟩
  rwa [Ideal.map_pow]

variable [IsDomain R] [IsFractionRing R F] [IsFractionRing S F] (hI : I ≠ ⊥)

include hI hp in
theorem exists_branches_congruence_le (d : ℕ) :
    ∃ N : ℕ, 0 < N ∧ fractionCongruence F (I.map f ^ N) d ≤
      fractionCongruence F I d := by
  cases d with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    rw [fractionCongruence, AddSubgroup.map_le_iff_le_comap, congruence_le_iff]
    exact fun _ i => Fin.elim0 i
  | succ n =>
    obtain ⟨N, hN, h⟩ := exists_symbol_bound_branches S F I hI hp n
    refine ⟨N, hN, ?_⟩
    rw [fractionCongruence, AddSubgroup.map_le_iff_le_comap, congruence_le_iff]
    intro a i hi
    rw [AddSubgroup.mem_comap, map_symbol]
    let b := unitInField S F ∘ a
    have h₀ : ∀ z : Fin (n + 1) → Fˣ, z 0 = b i →
        symbol z ∈ fractionCongruence F I (n + 1) := by
      intro z hz
      rw [← Fin.cons_self_tail z, ← prepend_symbol, hz]
      exact h _ hi _
    by_cases e : i = 0
    · exact h₀ b (by rw [e])
    have he := h₀ (update (update b i (b 0)) 0 (b i)) (update_self ..)
    rw [symbol_swap b i 0 e] at he
    exact (fractionCongruence F I _).neg_mem_iff.mp he

end Modification

end AlgebraicGeometry.RingMilnor
