/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportBranchIdeal
public import Nyll.SchemeTheory.Nisnevich.MilnorPrincipalUnits
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceDiagonal

/-! # Product decomposition of a normalized relative symbol in weight one

On a semilocal normalization the relative symbol quotient is the
product of the branch quotients. The isomorphism is induced by the
diagonal, with no auxiliary choices on rational symbols.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function IsLocalRing

namespace Modification

open DVR

variable {S : Type u} [CommRing S]
    (A : MaximalSpectrum S → Type u) [∀ p, CommRing (A p)] [∀ p, Algebra S (A p)]
    [∀ p, IsLocalization.AtPrime (A p) p.asIdeal] [∀ p, IsDomain (A p)]
    [∀ p, IsDiscreteValuationRing (A p)]

theorem exists_ideal_for_branch_moduli [Nontrivial S] [Finite (MaximalSpectrum S)]
    (I : ∀ p, Ideal (A p)) (hI : ∀ p, I p ≠ ⊥) :
    ∃ J : Ideal S, J ≠ ⊥ ∧ ∀ p, J.map (algebraMap S (A p)) = I p := by
  have h (p : MaximalSpectrum S) : ∃ n : ℕ, maximalIdeal (A p) ^ n = I p := by
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (A p)
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible (hI p) hπ
    exact ⟨n, by rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, hn]⟩
  choose e he using h
  have hm (p : MaximalSpectrum S) : (branchIdeal e).map (algebraMap S (A p)) = I p :=
    (branchIdeal_map e p (A p)).trans (he p)
  refine ⟨branchIdeal e, ?_, hm⟩
  obtain ⟨p, hp⟩ := Ideal.exists_maximal S
  let q : MaximalSpectrum S := ⟨p, hp⟩
  intro hz
  apply hI q
  rw [← hm, hz, Ideal.map_bot]

variable (F : Type u) [Field F] [Algebra S F]
    [∀ p, Algebra (A p) F] [∀ p, IsFractionRing (A p) F] [∀ p, IsScalarTower S (A p) F]

theorem pairwise_branch_valuations :
    Pairwise fun p q => ¬ (fractionDVF (A p) F).valuation.IsEquiv
      (fractionDVF (A q) F).valuation := by
  have h (p : MaximalSpectrum S) (x : S) :
      (fractionDVF (A p) F).valuation (algebraMap S F x) < 1 ↔ x ∈ p.asIdeal := by
    rw [IsScalarTower.algebraMap_apply S (A p) F]
    exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
      (IsDiscreteValuationRing.maximalIdeal (A p)) _).trans
        (IsLocalization.AtPrime.to_map_mem_maximal_iff (A p) p.asIdeal x)
  intro p q hpq he
  exact hpq (MaximalSpectrum.ext (Ideal.ext fun x =>
    (h p x).symm.trans (he.lt_one_iff_lt_one.trans (h q x))))

variable [IsFractionRing S F] (J : Ideal S)

local notation "L" => fun p => J.map (algebraMap S (A p))

omit [∀ p, IsDomain (A p)] [∀ p, IsDiscreteValuationRing (A p)]
    [∀ p, IsFractionRing (A p) F] in
theorem diagonal_one_ker :
    (diagonal A F (L) 1).ker = fractionCongruence F J 1 := by
  ext a
  rw [AddMonoidHom.mem_ker, funext_iff, mem_fractionCongruence_one_iff,
    mem_principal_iff_forall_localization A F]
  exact forall_congr' fun p => (QuotientAddGroup.eq_zero_iff _).trans
    (mem_fractionCongruence_one_iff _ _ _)

variable [Finite (MaximalSpectrum S)] (hJ : J ≠ ⊥)

/-- The normalized relative symbol quotient, split into its branch factors. -/
def branchProductEquiv :
    (K F 1 ⧸ fractionCongruence F J 1) ≃+
      ∀ p, K F 1 ⧸ fractionCongruence F (J.map (algebraMap S (A p))) 1 :=
  (QuotientAddGroup.quotientAddEquivOfEq (diagonal_one_ker A F J).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (diagonal A F (L) 1)
      (diagonal_surjective A F (pairwise_branch_valuations A F) (L) (by
        intro p
        have hi : Function.Injective (algebraMap S (A p)) := by
          intro x y he
          apply IsFractionRing.injective S F
          rw [IsScalarTower.algebraMap_apply S (A p) F x,
            IsScalarTower.algebraMap_apply S (A p) F y, he]
        exact (Ideal.map_eq_bot_iff_of_injective hi).not.mpr hJ) 0))

theorem branchProductEquiv_mk (a : K F 1) (p : MaximalSpectrum S) :
    branchProductEquiv A F J hJ (QuotientAddGroup.mk a) p = QuotientAddGroup.mk a := rfl

end Modification

end AlgebraicGeometry.RingMilnor
