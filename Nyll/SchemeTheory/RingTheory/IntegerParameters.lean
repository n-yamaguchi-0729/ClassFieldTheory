/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.StableParameters
public import Nyll.SchemeTheory.RingTheory.IntegerHeight

/-! # Keeping a regular cut horizontal in mixed characteristic -/

public section

universe u v

open IsLocalRing

namespace IsLocalization.AtPrime

variable {R : Type u} [CommRing R] [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R]
    (m : Ideal R) [m.IsMaximal] (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization.AtPrime S m] [IsRegularLocalRing S]

include m in
/-- A nonzero integer in the residual characteristic survives on
a horizontal branch, and this can be imposed to finite precision. -/
theorem exists_horizontal_parameters {n : ℕ} (hn : Cardinal.toNat (Algebra.trdeg ℤ R) = n) :
    ∃ (x : Fin n → S) (k : ℕ), 2 ≤ k ∧ ∀ y : Fin n → S,
      (∀ i, y i - x i ∈ maximalIdeal S ^ k) →
      ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : IsDiscreteValuationRing A)
        (_ : CharZero A) (f : S →+* A), Function.Surjective f ∧ ∀ i, f (y i) = 0 := by
  have hd : ringKrullDim S = ↑n + 1 := by
    rw [ringKrullDim_eq_height m S, m.height_of_finiteType_int, hn]
    norm_cast
  have := IsLocalization.AtPrime.faithfulSMul S R m
  have : CharZero S := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R S)
  obtain ⟨p, hpm, hp⟩ := Submodule.exists_mem_ne_zero_of_ne_bot m.under_int_ne_bot_of_finiteType
  obtain ⟨x, k, hk, hx⟩ := IsRegularLocalRing.exists_stable_parameters hd (p : S)
    (by exact_mod_cast hp)
  refine ⟨x, k, hk, fun y hy ↦ ?_⟩
  obtain ⟨A, _, _, _, f, hf, hp', he⟩ := hx y hy
  have : CharZero A := by
    apply charZero_of_injective_ringHom (f := f.comp (algebraMap ℤ S))
    rw [RingHom.injective_iff_ker_eq_bot]
    let I := RingHom.ker (f.comp (algebraMap ℤ S))
    have hI : I ≤ m.under ℤ := by
      intro z hz
      change algebraMap ℤ R z ∈ m
      rw [← to_map_mem_maximal_iff S m, ← IsScalarTower.algebraMap_apply]
      exact mem_nonunits_iff.mp (fun hu ↦ (hu.map f).ne_zero hz)
    by_contra h
    have heq : I = m.under ℤ := (Ideal.IsPrime.isMaximal_of_ne_bot
      (RingHom.ker_isPrime (f.comp (algebraMap ℤ S))) h).eq_of_le
        (inferInstance : (m.under ℤ).IsPrime).ne_top hI
    have hm : p ∈ I := heq.symm ▸ hpm
    exact hp' (show f (algebraMap ℤ S p) = 0 from hm)
  exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, f, hf, he⟩

end IsLocalization.AtPrime
