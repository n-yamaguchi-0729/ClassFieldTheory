/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.BranchNormDeterminant
public import Mathlib.RingTheory.LocalProperties.Basic

/-! # Norm calculation on one factor modulo an ideal

Suppose a maximal localization induces an isomorphism on the
quotients by the extended ideal. An element congruent to a base
scalar there and to one at every other maximal ideal has norm
congruent to the given scalar. The ambient finite free algebra
need not be étale at the remaining primes. -/

@[expose] public section

noncomputable section

universe u

open scoped nonZeroDivisors
open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.BranchNorm

open Module Algebra

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (T : MaximalSpectrum S → Type u) [∀ p, CommRing (T p)] [∀ p, Algebra S (T p)]
    [∀ p, IsLocalization.AtPrime (T p) p.asIdeal]
    [∀ p, Algebra R (T p)] [∀ p, IsScalarTower R S (T p)]

theorem mem_of_all_localizations (J : Ideal R) {s : S}
    (h : ∀ p, algebraMap S (T p) s ∈ J.map (algebraMap R (T p))) :
    s ∈ J.map (algebraMap R S) := by
  apply Ideal.mem_of_localization_maximal
  intro m hm
  let p : MaximalSpectrum S := ⟨m, hm⟩
  have e := h p
  rw [IsScalarTower.algebraMap_eq R S (T p), ← Ideal.map_map] at e
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl
    (Localization.AtPrime m) _ _).mpr
      ((IsLocalization.algebraMap_mem_map_algebraMap_iff p.asIdeal.primeCompl (T p) _ _).mp e)

variable [Module.Finite R S] [Module.Free R S]

theorem norm_at_single_factor (J : Ideal R) (p : MaximalSpectrum S)
    (hs : ∀ z : T p, ∃ r : R, algebraMap R (T p) r - z ∈ J.map (algebraMap R (T p)))
    (hi : ∀ r : R, algebraMap R (T p) r ∈ J.map (algebraMap R (T p)) → r ∈ J)
    (w : S) (a : R)
    (ha : algebraMap S (T p) w - algebraMap R (T p) a ∈ J.map (algebraMap R (T p)))
    (hw : ∀ q ≠ p, algebraMap S (T q) w - 1 ∈ J.map (algebraMap R (T q))) :
    norm R w - a ∈ J := by
  classical
  let b := Module.Free.chooseBasis R S
  let v := w - 1
  choose r hr using fun i => hs (algebraMap S (T p) (b i))
  have hv (i) : v * b i - r i • v ∈ J.map (algebraMap R S) := by
    rw [Algebra.smul_def, mul_comm (algebraMap R S (r i)), ← mul_sub]
    apply mem_of_all_localizations T
    intro q
    rw [map_mul, map_sub _ (b i), ← IsScalarTower.algebraMap_apply]
    by_cases e : q = p
    · subst q
      apply Ideal.mul_mem_left
      rw [← neg_sub, neg_mem_iff]
      exact hr i
    · apply Ideal.mul_mem_right
      rw [show v = w - 1 from rfl, map_sub, map_one]
      exact hw q e
  let z := ∑ i, r i * b.repr v i
  have hz : algebraMap R S z - v = ∑ i, b.repr v i • (algebraMap R S (r i) - b i) := by
    simp only [smul_sub, Finset.sum_sub_distrib, Basis.sum_repr, z, map_sum, map_mul]
    exact congrArg (· - v) (Finset.sum_congr rfl fun i _ =>
      (mul_comm _ _).trans (Algebra.smul_def _ _).symm)
  have hm : algebraMap R (T p) z - algebraMap S (T p) v ∈ J.map (algebraMap R (T p)) := by
    rw [IsScalarTower.algebraMap_apply R S (T p) z, ← map_sub, hz, map_sum]
    apply Ideal.sum_mem
    intro i _
    rw [Algebra.smul_def, map_mul, map_sub _ (algebraMap R S (r i)),
      ← IsScalarTower.algebraMap_apply R S (T p) (r i)]
    exact Ideal.mul_mem_left _ _ (hr i)
  have hc : 1 + z - a ∈ J := by
    apply hi
    rw [map_sub, map_add, map_one]
    rw [show v = w - 1 from rfl, map_sub, map_one, sub_sub_eq_add_sub, add_comm] at hm
    have e := Ideal.add_mem _ hm ha
    rw [sub_add_sub_cancel] at e
    exact e
  have he := norm_one_add_congr J b v r hv
  rw [show 1 + v = w from add_sub_cancel _ _] at he
  rw [← sub_add_sub_cancel (norm R w) (1 + z) a]
  exact J.add_mem he hc

end AlgebraicGeometry.RingMilnor.BranchNorm
