/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Rational points of affine opens over prescribed finite extensions -/

public section

universe u

open CategoryTheory TopologicalSpace MvPolynomial

namespace AlgebraicGeometry

variable {k ι : Type u} [Field k] [Finite ι]

/-- A nonzero polynomial has a nonzero value in each finite extension
whose cardinality exceeds its total degree. -/
theorem exists_aeval_ne_zero_of_totalDegree_lt {f : MvPolynomial ι k} (hf : f ≠ 0)
    (K : Type u) [Field K] [Finite K] [Algebra k K] (h : f.totalDegree < Nat.card K) :
    ∃ a : ι → K, MvPolynomial.aeval a f ≠ 0 := by
  let := Fintype.ofFinite K
  let g := MvPolynomial.map (algebraMap k K) f
  have hd : g.totalDegree = f.totalDegree := by
    unfold g MvPolynomial.totalDegree
    rw [MvPolynomial.support_map_of_injective _ (algebraMap k K).injective]
  have hg : g ∈ restrictDegree ι K (Fintype.card K - 1) := by
    apply restrictTotalDegree_le_restrictDegree _ _ _
    rw [mem_restrictTotalDegree, hd, Fintype.card_eq_nat_card]
    exact Nat.le_pred_of_lt h
  by_contra! hz
  have he : g = 0 := by
    apply MvPolynomial.eq_zero_of_eval_eq_zero _ _ g _ hg
    intro a
    unfold g
    rw [MvPolynomial.eval_map]
    exact hz a
  apply hf
  apply MvPolynomial.map_injective (algebraMap k K) (algebraMap k K).injective
  rw [map_zero]
  exact he

/-- A nonempty open of the spectrum of a polynomial ring over a finite field
has a point over every sufficiently large extension. -/
theorem exists_aeval_mem_open_of_finrank [Finite k]
    (U : (Spec (.of (MvPolynomial ι k))).Opens) (hU : U.carrier.Nonempty) :
    ∃ N : ℕ, ∀ (K : Type u) [Field K] [Finite K] [Algebra k K],
      N ≤ Module.finrank k K → ∃ a : ι → K, ∀ p : Spec (.of K),
        Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) a).toRingHom) p ∈ U := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨_, ⟨f, rfl⟩, hfx, hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx U.isOpen
  have hf : f ≠ 0 := by
    change f ∉ x.asIdeal at hfx
    exact fun h ↦ hfx (h.symm ▸ Ideal.zero_mem _)
  refine ⟨f.totalDegree, ?_⟩
  intro K _ _ _ hd
  have hc : f.totalDegree < Nat.card K := by
    rw [Module.natCard_eq_pow_finrank (K := k)]
    exact hd.trans_lt (Nat.lt_pow_self Finite.one_lt_card)
  obtain ⟨a, ha⟩ := exists_aeval_ne_zero_of_totalDegree_lt hf K hc
  refine ⟨a, fun p ↦ hfU ?_⟩
  have hp : p = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  rw [hp]
  change MvPolynomial.aeval a f ∉ IsLocalRing.maximalIdeal K
  simpa only [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] using ha

namespace AffineSpace

omit [Finite ι] in
/-- Under the polynomial presentation of affine space, its point with
given coordinates is the map on spectra induced by evaluation. -/
theorem homOfVector_eq_specMap_aeval {K : Type u} [Field K] [Algebra k K] (a : ι → K) :
    homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k K)))
        (fun i ↦ (Scheme.ΓSpecIso (.of K)).inv (a i)) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) a).toRingHom) ≫
        (SpecIso ι (.of k)).inv := by
  apply hom_ext
  · rw [homOfVector_over, Category.assoc, SpecIso_inv_over, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    have he : (MvPolynomial.aeval a).toRingHom.comp (C : k →+* MvPolynomial ι k) =
        algebraMap k K := RingHom.ext (MvPolynomial.aeval (R := k) a).commutes
    rw [he]
  intro i
  rw [homOfVector_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.comp_apply]
  exact congrArg (Scheme.ΓSpecIso (.of K)).inv (MvPolynomial.aeval_X (R := k) a i).symm

/-- Over a finite field an open in affine space with nonempty underlying set
has a rational point over every sufficiently large finite extension. -/
theorem exists_vector_mem_open_of_finrank [Finite k]
    (U : (𝔸(ι; Spec (.of k))).Opens) (hU : U.carrier.Nonempty) :
    ∃ N : ℕ, ∀ (K : Type u) [Field K] [Finite K] [Algebra k K],
      N ≤ Module.finrank k K → ∃ a : ι → K, ∀ p : Spec (.of K),
        homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k K)))
          (fun i ↦ (Scheme.ΓSpecIso (.of K)).inv (a i)) p ∈ U := by
  let e := SpecIso ι (.of k)
  let V := e.inv ⁻¹ᵁ U
  have hV : V.carrier.Nonempty := by
    obtain ⟨x, hx⟩ := hU
    refine ⟨e.hom x, ?_⟩
    change e.inv (e.hom x) ∈ U
    rw [← Scheme.Hom.comp_apply, e.hom_inv_id]
    exact hx
  obtain ⟨N, hN⟩ := exists_aeval_mem_open_of_finrank V hV
  refine ⟨N, ?_⟩
  intro K _ _ _ h
  obtain ⟨a, ha⟩ := hN K h
  refine ⟨a, fun p ↦ ?_⟩
  rw [homOfVector_eq_specMap_aeval, Scheme.Hom.comp_apply]
  exact ha p

/-- In particular we may arrange a prescribed sufficiently large extension degree. -/
theorem exists_vector_mem_open_of_degree [Finite k]
    (U : (𝔸(ι; Spec (.of k))).Opens) (hU : U.carrier.Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Module.finrank k K = n ∧ ∃ a : ι → K, ∀ p : Spec (.of K),
        homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k K)))
          (fun i ↦ (Scheme.ΓSpecIso (.of K)).inv (a i)) p ∈ U := by
  obtain ⟨N, hN⟩ := exists_vector_mem_open_of_finrank U hU
  refine ⟨N + 1, ?_⟩
  intro n hn
  have : NeZero n := ⟨(lt_of_le_of_lt (Nat.zero_le N) hn).ne'⟩
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  let K := ULift.{u} (FiniteField.Extension k (ringChar k) n)
  have hd : Module.finrank k K = n := by
    unfold K
    rw [finrank_ulift, FiniteField.finrank_extension]
  exact ⟨K, inferInstance, inferInstance, inferInstance, hd, hN K (hd.symm ▸ Nat.le_of_lt hn)⟩

/-- A nonempty open of affine space has a parameter tuple over finite
extensions of arbitrarily large degree coprime to a prescribed integer. -/
theorem exists_vector_mem_open_coprime [Finite k]
    (U : (𝔸(ι; Spec (.of k))).Opens) (hU : U.carrier.Nonempty)
    (m b : ℕ) (hm : 0 < m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      b < Module.finrank k K ∧ Nat.Coprime (Module.finrank k K) m ∧
      ∃ a : ι → K, ∀ p : Spec (.of K),
        homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k K)))
          (fun i ↦ (Scheme.ΓSpecIso (.of K)).inv (a i)) p ∈ U := by
  obtain ⟨N, hN⟩ := exists_vector_mem_open_of_degree U hU
  let d := max b N
  have h : d ≤ d * m := Nat.le_mul_of_pos_right d hm
  obtain ⟨K, hK, fK, aK, hd, hv⟩ :=
    hN (d * m + 1) ((le_max_right b N).trans (h.trans (Nat.le_succ _)))
  refine ⟨K, hK, fK, aK, ?_, ?_, hv⟩
  · rw [hd]
    exact Nat.lt_succ_of_le ((le_max_left _ _).trans h)
  rw [hd, Nat.coprime_mul_right_add_left]
  exact Nat.coprime_one_left _

end AffineSpace

end AlgebraicGeometry
