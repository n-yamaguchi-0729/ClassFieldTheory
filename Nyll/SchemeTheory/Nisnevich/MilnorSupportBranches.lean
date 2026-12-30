/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportConductorFactors
public import Mathlib.RingTheory.DedekindDomain.PID
public import Mathlib.RingTheory.QuasiFinite.Basic

/-! # Simultaneous conductor estimate on all branches of a curve point

A finite Dedekind normalization of a local ring is semilocal. A nonzero
conductor element in the maximal ideal is divisible by every irreducible
element upstairs. The resulting explicit symbol level is reached by a
power of any ideal supported at the closed point.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function IsLocalRing

namespace Modification

open DVR

variable {R : Type u} [CommRing R] [IsLocalRing R]
    (S : Type u) [CommRing S] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S]

local notation "f" => algebraMap R S

omit [IsDedekindDomain S] in
theorem map_le_branch (I : Ideal R) (hp : I ≠ ⊤) (p : Ideal S) [p.IsMaximal] :
    I.map f ≤ p := by
  have h := IsLocalRing.eq_maximalIdeal
    (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) p)
  exact Ideal.map_le_iff_le_comap.mpr ((le_maximalIdeal hp).trans h.ge)

omit [IsDedekindDomain S] in
include R in
theorem finite_branches : {p : Ideal S | p.IsMaximal}.Finite := by
  apply (Algebra.QuasiFinite.finite_primesOver (S := S) (maximalIdeal R)).subset
  intro p hp
  have : p.IsMaximal := hp
  exact ⟨hp.isPrime, ⟨(IsLocalRing.eq_maximalIdeal
    (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) p)).symm⟩⟩

theorem irreducible_dvd_map (I : Ideal R) (hp : I ≠ ⊤) (c : R) (hc : c ∈ I)
    (p : S) (h : Irreducible p) : p ∣ f c := by
  have : IsPrincipalIdealRing S := IsPrincipalIdealRing.of_finite_maximals
    (finite_branches (R := R) S)
  have hs : (Ideal.span {p}).IsPrime :=
    (Ideal.span_singleton_prime h.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp h)
  have : (Ideal.span {p}).IsMaximal :=
    hs.isMaximal_of_ne_bot (by rw [Ne, Ideal.span_singleton_eq_bot]; exact h.ne_zero)
  exact Ideal.mem_span_singleton.mp
    (map_le_branch S I hp _ (Ideal.mem_map_of_mem _ hc))

theorem exists_pow_map_le (I : Ideal R) (hp : I ≠ ⊤) (J : Ideal S) (hJ : J ≠ ⊥) :
    ∃ N : ℕ, 0 < N ∧ I.map f ^ N ≤ J := by
  have h : I.map f ≤ J.radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro p ⟨hle, hpr⟩
    have : p.IsMaximal := hpr.isMaximal_of_ne_bot (ne_bot_of_le_ne_bot hJ hle)
    exact map_le_branch S I hp p
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
  exact ⟨n + 1, Nat.succ_pos _, (Ideal.pow_le_pow_right n.le_succ).trans hn⟩

variable [IsDomain R] (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    [Algebra S F] [IsFractionRing S F] [IsScalarTower R S F]
    (I : Ideal R) (hI : I ≠ ⊥) (hp : I ≠ ⊤)

include hI hp in
theorem exists_symbol_bound_branches (n : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : Sˣ, (x : S) - 1 ∈ I.map f ^ N →
      ∀ a : Fin n → Fˣ, prepend (unitInField S F x) (symbol a) ∈
        fractionCongruence F I (n + 1) := by
  obtain ⟨c, hc0, hc⟩ := exists_conductor_inside S F I hI
  have hcf : Function.Injective (f) := by
    intro r s he
    apply IsFractionRing.injective R F
    rw [IsScalarTower.algebraMap_apply R S F r, IsScalarTower.algebraMap_apply R S F s, he]
  have hc' : f c ≠ 0 := (map_ne_zero_iff _ hcf).mpr hc0
  have hci : c ∈ I := by
    obtain ⟨r, hr, h⟩ := hc 1
    exact hcf (h.trans (mul_one _)) ▸ hr
  let δ := f c * (f c ^ 2 * f c) ^ n
  have hδ : δ ≠ 0 := mul_ne_zero hc' (pow_ne_zero n (mul_ne_zero (pow_ne_zero _ hc') hc'))
  obtain ⟨N, hN, he⟩ := exists_pow_map_le S I hp (Ideal.span {δ})
    (by rwa [Ne, Ideal.span_singleton_eq_bot])
  exact ⟨N, hN, fun x hx => symbolControl_common_level F I hp hc hc'
    (irreducible_dvd_map S I hp c hci) n x (Ideal.mem_span_singleton.mp (he hx))⟩

end Modification

end AlgebraicGeometry.RingMilnor
