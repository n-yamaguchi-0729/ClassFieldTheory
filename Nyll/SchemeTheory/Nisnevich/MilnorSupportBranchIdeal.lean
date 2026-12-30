/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportPrincipalLocal
public import Mathlib.RingTheory.DedekindDomain.Basic

/-! # Encoding a family of branch depths by one ideal

In a semilocal ring the product of the assigned powers of maximal
ideals has exactly the assigned localizations. On a semilocal Dedekind
domain these products are cofinal among nonzero ideals.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function IsLocalRing

namespace Modification

open DVR

variable {S : Type u} [CommRing S] [Finite (MaximalSpectrum S)]

/-- One ideal imposing the assigned orders on all branches. -/
def branchIdeal (e : MaximalSpectrum S → ℕ) : Ideal S :=
  let := Fintype.ofFinite (MaximalSpectrum S)
  ∏ p, p.asIdeal ^ e p

theorem branchIdeal_constant (n : ℕ) :
    branchIdeal (fun _ : MaximalSpectrum S => n) =
      branchIdeal (fun _ : MaximalSpectrum S => 1) ^ n := by
  let := Fintype.ofFinite (MaximalSpectrum S)
  unfold branchIdeal
  simp only [pow_one, Finset.prod_pow]

theorem branchIdeal_le (e : MaximalSpectrum S → ℕ) (p : MaximalSpectrum S) :
    branchIdeal e ≤ p.asIdeal ^ e p := by
  let := Fintype.ofFinite (MaximalSpectrum S)
  exact Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ p))

theorem branchIdeal_map (e : MaximalSpectrum S → ℕ) (p : MaximalSpectrum S)
    (T : Type u) [CommRing T] [Algebra S T] [IsLocalization.AtPrime T p.asIdeal]
    [IsLocalRing T] :
    (branchIdeal e).map (algebraMap S T) = maximalIdeal T ^ e p := by
  classical
  let := Fintype.ofFinite (MaximalSpectrum S)
  let m := Ideal.mapHom (algebraMap S T)
  change m (∏ q, q.asIdeal ^ e q) = _
  rw [map_prod, Finset.prod_eq_single_of_mem p (Finset.mem_univ p)]
  · rw [map_pow]
    exact congrArg (fun I : Ideal T => I ^ e p)
      (IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal T)
  intro q _ hq
  have hn : ¬q.asIdeal ≤ p.asIdeal :=
    fun h => hq (MaximalSpectrum.ext (q.isMaximal.eq_of_le p.isMaximal.ne_top h))
  have h : m q.asIdeal = 1 := by
    rw [Ideal.one_eq_top]
    exact IsLocalization.AtPrime.map_eq_top_of_not_le (S := T) hn
  rw [map_pow, h, one_pow]

theorem exists_branchIdeal_constant_le [IsDedekindDomain S] (J : Ideal S) (hJ : J ≠ ⊥) :
    ∃ N : ℕ, 0 < N ∧ branchIdeal (fun _ : MaximalSpectrum S => N) ≤ J := by
  have h : branchIdeal (fun _ : MaximalSpectrum S => 1) ≤ J.radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro p ⟨hle, hpr⟩
    let q : MaximalSpectrum S := ⟨p, hpr.isMaximal_of_ne_bot (ne_bot_of_le_ne_bot hJ hle)⟩
    exact (branchIdeal_le _ q).trans (pow_one q.asIdeal).le
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  rw [branchIdeal_constant]
  exact (Ideal.pow_le_pow_right n.le_succ).trans hn

variable (A : MaximalSpectrum S → Type u) [∀ p, CommRing (A p)] [∀ p, Algebra S (A p)]
    [∀ p, IsLocalization.AtPrime (A p) p.asIdeal] [∀ p, IsLocalRing (A p)]
    (F : Type u) [Field F] [Algebra S F] [IsFractionRing S F] [∀ p, Algebra (A p) F]
    [∀ p, IsScalarTower S (A p) F]

theorem mem_principal_branchIdeal_iff (e : MaximalSpectrum S → ℕ) (x : Fˣ) :
    x ∈ principal F (branchIdeal e) ↔
      ∀ p, x ∈ principal F (maximalIdeal (A p) ^ e p) := by
  rw [mem_principal_iff_forall_localization A F]
  exact forall_congr' fun p => by rw [branchIdeal_map e p (A p)]

end Modification

end AlgebraicGeometry.RingMilnor
