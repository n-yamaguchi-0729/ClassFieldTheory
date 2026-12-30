/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceShiftSections

/-! # Choosing a common denominator along several points

Over an affine open, denominators of a fixed rational function admitting
numerator congruent to the denominator form an ideal. Prime avoidance
gives a single expression witnessing the modulus at any finite collection
of points where the function is principal. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor

private theorem exists_avoiding_primes {ι R : Type*} [Finite ι] [CommRing R]
    (P : ι → Ideal R) (hP : ∀ i, (P i).IsPrime) (L J : Ideal R) (hn : ¬ L ≤ J)
    (h : ∀ i, ∃ d ∈ L, d ∉ P i) : ∃ d ∈ L, d ∉ J ∧ ∀ i, d ∉ P i := by
  let t := insert J (Set.range P)
  have ht : t.Finite := (Set.finite_range P).insert J
  have hp : ∀ p ∈ t, p ≠ J → p ≠ J → p.IsPrime := by
    rintro p (rfl | ⟨y, rfl⟩) hne _
    · exact (hne rfl).elim
    · exact hP y
  have ha : ¬ (L : Set R) ⊆ ⋃ p ∈ t, (p : Set R) := by
    intro ha
    obtain ⟨p, hpt, hl⟩ := (Ideal.subset_union_prime_finite ht J J hp).mp ha
    rcases hpt with rfl | ⟨y, rfl⟩
    · exact hn hl
    · obtain ⟨d, hd, hy⟩ := h y
      exact hy (hl hd)
  obtain ⟨d, hd, hdt⟩ := Set.not_subset.mp ha
  have he (p : Ideal R) (hpt : p ∈ t) : d ∉ p :=
    fun h => hdt (Set.mem_iUnion₂.mpr ⟨p, hpt, h⟩)
  exact ⟨d, hd, he _ (Set.mem_insert J _), fun i =>
    he _ (Set.mem_insert_of_mem _ (Set.mem_range_self i))⟩

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (s : Set X) (hs : s.Finite) (hmem : s ⊆ U)

include hs hU hmem in
theorem exists_basicOpen_avoiding (L J : Ideal Γ(X, U)) (hn : ¬ L ≤ J)
    (h : ∀ y ∈ s, ∃ d ∈ L, y ∈ X.basicOpen d) :
    ∃ d ∈ L, d ∉ J ∧ s ⊆ X.basicOpen d := by
  let P := fun y : s => (hU.primeIdealOf ⟨y.val, hmem y.property⟩).asIdeal
  let : Finite s := hs
  have hh (y : s) : ∃ d ∈ L, d ∉ P y := by
    obtain ⟨d, hd, hy⟩ := h y y.property
    exact ⟨d, hd, (hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨y, hmem y.property⟩ d).mp hy⟩
  obtain ⟨d, hd, hdJ, he⟩ := exists_avoiding_primes P (fun y =>
    (hU.primeIdealOf ⟨y.val, hmem y.property⟩).isPrime) L J hn hh
  exact ⟨d, hd, hdJ, fun y hy =>
    (hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨y, hmem hy⟩ d).mpr (he ⟨y, hy⟩)⟩

variable [IsIntegral X] [Nonempty U] (I : X.IdealSheafData) (u : X.functionFieldˣ)

local notation "F" => X.functionField
local notation "g" => X.germToFunctionField U

/-- Denominators whose numerator satisfies the congruence over this open. -/
def ratioDenominators : Ideal Γ(X, U) where
  carrier := {d | ∃ a, a - d ∈ I.ideal ⟨U, hU⟩ ∧ (u : F) * g d = g a}
  zero_mem' := ⟨0, by rw [sub_zero]; exact Submodule.zero_mem _,
    by rw [map_zero, mul_zero]⟩
  add_mem' := by
    rintro d e ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
    refine ⟨a + b, ?_, ?_⟩
    · rw [add_sub_add_comm]
      exact Submodule.add_mem _ ha hb
    · rw [map_add, mul_add, ea, eb, map_add]
  smul_mem' := by
    rintro c d ⟨a, ha, ea⟩
    refine ⟨c * a, ?_, ?_⟩
    · rw [smul_eq_mul, ← mul_sub]
      exact Ideal.mul_mem_left _ c ha
    · rw [smul_eq_mul, map_mul, mul_left_comm, ea, map_mul]

theorem mem_basicOpen_numerator {a d : Γ(X, U)} (he : (u : F) * g d = g a)
    {y : X} (hu : u ∈ regularUnits y) (hd : y ∈ X.basicOpen d) :
    y ∈ X.basicOpen a := by
  have hy := X.basicOpen_le d hd
  let f := X.presheaf.germ U y hy
  obtain ⟨v, _, hv⟩ := (DVR.mem_principal _ _ _).mp hu
  have e : (v : X.presheaf.stalk y) * f d = f a := by
    apply IsFractionRing.injective (X.presheaf.stalk y) (F)
    rw [map_mul, hv]
    exact ((congrArg ((u : F) * ·) (X.algebraMap_germ_eq_germToFunctionField hy d)).trans
      he).trans (X.algebraMap_germ_eq_germToFunctionField hy a).symm
  apply (X.mem_basicOpen _ _ hy).mpr
  rw [← e]
  exact v.isUnit.mul ((X.mem_basicOpen _ _ hy).mp hd)

include hs hmem in
theorem exists_common_ratio (hne : s.Nonempty) (hu : ∀ y ∈ s, u ∈ principalAt I y) :
    ∃ a d : Γ(X, U), a - d ∈ I.ideal ⟨U, hU⟩ ∧ (u : F) * g d = g a ∧
      s ⊆ X.basicOpen a ∧ s ⊆ X.basicOpen d := by
  let L := ratioDenominators hU I u
  have h (y : X) (hy : y ∈ s) : ∃ d ∈ L, y ∈ X.basicOpen d := by
    obtain ⟨a, d, ha, e, _, hd⟩ := exists_ratio_of_principalAt I hU y (hmem hy) (hu y hy)
    exact ⟨d, ⟨a, ha, e⟩, hd⟩
  obtain ⟨z, hz⟩ := hne
  let J := (hU.primeIdealOf ⟨z, hmem hz⟩).asIdeal
  have hn : ¬ L ≤ J := by
    obtain ⟨d, hd, he⟩ := h z hz
    exact fun h => (hU.mem_basicOpen_iff_notMem_primeIdealOf _ d).mp he (h hd)
  obtain ⟨d, ⟨a, ha, e⟩, _, hd⟩ := exists_basicOpen_avoiding hU s hs hmem L J hn h
  exact ⟨a, d, ha, e, fun y hy =>
    mem_basicOpen_numerator u e (DVR.principal_mono _ le_top (hu _ hy)) (hd hy), hd⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
