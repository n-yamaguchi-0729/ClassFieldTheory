/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportBranchIdeal
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportBranches
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportPrincipalComparison
import StacksFrontier.AlgebraicGeometry.SemilocalFibre.Basic

/-! # A common depth on the branches over a singular point

Take the same order at every maximal ideal of a finite Dedekind
normalization. In weight one, any power of their product contained
in the conductor bound suffices. In higher weights it suffices to make
just one entry deep at all branches.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function IsLocalRing

namespace Modification

open DVR Stacks.RingTheory.SemilocalModuleFinite

variable {R : Type u} [CommRing R] [IsLocalRing R]
    (S : Type u) [CommRing S] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S]

variable [IsDomain R]
    (A : MaximalSpectrum S → Type u) [∀ p, CommRing (A p)] [∀ p, Algebra S (A p)]
    [∀ p, IsLocalization.AtPrime (A p) p.asIdeal] [∀ p, IsLocalRing (A p)]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    [Algebra S F] [IsFractionRing S F] [IsScalarTower R S F]
    [∀ p, Algebra (A p) F] [∀ p, IsScalarTower S (A p) F]
    (I : Ideal R) (hI : I ≠ ⊥) (hp : I ≠ ⊤)

include hI hp in
theorem exists_common_principal_depth :
    ∃ N : ℕ, 0 < N ∧ ∀ x : Fˣ,
      (∀ p, x ∈ principal F (maximalIdeal (A p) ^ N)) → x ∈ principal F I := by
  have := finite_maximalSpectrum_of_moduleFinite_of_isLocalRing R S
  obtain ⟨c, hc0, hc⟩ := exists_conductor_inside S F I hI
  have hc' : algebraMap R S c ≠ 0 := by
    intro he
    apply hc0
    apply IsFractionRing.injective R F
    rw [IsScalarTower.algebraMap_apply R S F c, he, map_zero, map_zero]
  obtain ⟨N, hN, h⟩ := exists_branchIdeal_constant_le (Ideal.span {algebraMap R S c})
    (by rwa [Ne, Ideal.span_singleton_eq_bot])
  exact ⟨N, hN, fun x hx => principal_le_of_carriesInto S F I hp hc h
    ((mem_principal_branchIdeal_iff A F _ x).mpr hx)⟩

include hI hp in
theorem exists_common_symbol_depth (d : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (a : Fin d → Fˣ) (i : Fin d),
      (∀ p, a i ∈ principal F (maximalIdeal (A p) ^ N)) →
        symbol a ∈ fractionCongruence F I d := by
  have := finite_maximalSpectrum_of_moduleFinite_of_isLocalRing R S
  cases d with
  | zero => exact ⟨1, zero_lt_one, fun _ i => Fin.elim0 i⟩
  | succ n =>
    obtain ⟨k, _, h⟩ := exists_symbol_bound_branches S F I hI hp n
    have hinj : Function.Injective (algebraMap R S) := by
      intro a b he
      apply IsFractionRing.injective R F
      rw [IsScalarTower.algebraMap_apply R S F a, IsScalarTower.algebraMap_apply R S F b, he]
    have hi : I.map (algebraMap R S) ≠ ⊥ :=
      (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr hI
    obtain ⟨N, hN, hN'⟩ := exists_branchIdeal_constant_le (I.map (algebraMap R S) ^ k)
      (pow_ne_zero _ hi)
    have h₀ : ∀ b : Fin (n + 1) → Fˣ,
        (∀ p, b 0 ∈ principal F (maximalIdeal (A p) ^ N)) →
        symbol b ∈ fractionCongruence F I (n + 1) := by
      intro b hb
      obtain ⟨u, hu, he⟩ := (mem_principal _ _ _).mp
        ((mem_principal_branchIdeal_iff A F (fun _ => N) _).mpr hb)
      have e : unitInField S F u = b 0 := Units.ext he
      rw [← Fin.cons_self_tail b, ← prepend_symbol, ← e]
      exact h u (hN' hu) _
    refine ⟨N, hN, fun a i ha => ?_⟩
    by_cases e : i = 0
    · exact h₀ a (e ▸ ha)
    have he := h₀ (update (update a i (a 0)) 0 (a i)) (by rwa [update_self])
    rw [symbol_swap a i 0 e] at he
    exact (fractionCongruence F I _).neg_mem_iff.mp he

end Modification

end AlgebraicGeometry.RingMilnor
