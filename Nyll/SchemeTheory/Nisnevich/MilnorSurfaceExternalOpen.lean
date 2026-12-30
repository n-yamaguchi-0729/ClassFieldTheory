/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceDenominator
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceDepth
public import Nyll.SchemeTheory.Nisnevich.Punctures

/-! # Separating a point from finitely many exterior primes

Let `x` be a point and let the primes in `s` have DVR stalks. Assume
none specializes to `x`. We construct sections invertible at `x` which
satisfy arbitrary prescribed nonzero ideal conditions at these primes.
We also construct sections in the ideal of the modulus at `x` which
are invertible at every prime in `s`. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.Modification

variable {X : Scheme.{u}} [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) (I : X.IdealSheafData)

include hU hx in
theorem exists_section_external_ideal (y : X) (hy : y ∈ U) (h : ¬ y ⤳ x)
    [IsDiscreteValuationRing (X.presheaf.stalk y)]
    (J : Ideal (X.presheaf.stalk y)) (hJ : J ≠ ⊥) :
    ∃ d : Γ(X, U), IsUnit (X.presheaf.germ U x hx d) ∧ X.presheaf.germ U y hy d ∈ J := by
  obtain ⟨d, hd, e⟩ := hU.exists_basicOpen_le (V := awayPoint y)
    ⟨x, (mem_awayPoint _ _).mpr h⟩ hx
  have hm : X.presheaf.germ U y hy d ∈ maximalIdeal (X.presheaf.stalk y) := by
    intro hu
    exact (mem_awayPoint _ _).mp (hd ((X.mem_basicOpen d y hy).mpr hu)) (specializes_refl _)
  refine ⟨d ^ idealDepth J, ?_, ?_⟩
  · rw [map_pow]
    exact ((X.mem_basicOpen d x hx).mp e).pow _
  · rw [map_pow]
    have h := Ideal.pow_mem_pow hm (idealDepth J)
    rwa [pow_idealDepth hJ] at h

include hU in
theorem exists_clear_stalkIdeal (y : X) (hy : y ∈ U) {d : Γ(X, U)}
    (hd : X.presheaf.germ U y hy d ∈ I.stalkIdeal y) :
    ∃ c : Γ(X, U), y ∈ X.basicOpen c ∧ d * c ∈ I.ideal ⟨U, hU⟩ := by
  let z : U := ⟨y, hy⟩
  let P := (hU.primeIdealOf z).asIdeal
  let S := X.presheaf.stalk y
  let : Algebra Γ(X, U) S := TopCat.Presheaf.algebra_section_stalk X.presheaf z
  let : IsLocalization.AtPrime S P := hU.isLocalization_stalk z
  rw [I.stalkIdeal_eq_map_ideal y ⟨U, hU⟩ hy] at hd
  obtain ⟨⟨a, c⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl S).mp hd
  have he : d * (c : Γ(X, U)) = (a : Γ(X, U)) := by
    apply germ_injective_of_isIntegral X y hy
    rw [map_mul]
    exact e
  exact ⟨c, (X.mem_basicOpen _ y hy).mpr (IsLocalization.map_units S c), he.symm ▸ a.property⟩

variable (s : Set X) (hs : s.Finite) (hmem : s ⊆ U) (ho : ∀ y ∈ s, ¬ y ⤳ x)
    (hv : ∀ y ∈ s, IsDiscreteValuationRing (X.presheaf.stalk y))

include hU hx hs hmem ho hv in
theorem exists_section_external_ideals (J : ∀ y : X, y ∈ s → Ideal (X.presheaf.stalk y))
    (hJ : ∀ y, ∀ hy : y ∈ s, J y hy ≠ ⊥) :
    ∃ k : Γ(X, U), IsUnit (X.presheaf.germ U x hx k) ∧
      ∀ y, ∀ hy : y ∈ s, X.presheaf.germ U y (hmem hy) k ∈ J y hy := by
  let := hs.fintype
  have H (y : s) : ∃ d : Γ(X, U), IsUnit (X.presheaf.germ U x hx d) ∧
      X.presheaf.germ U y.val (hmem y.property) d ∈ J _ y.property := by
    let := hv y y.property
    exact exists_section_external_ideal hU x hx y (hmem y.property) (ho y y.property) _
      (hJ y y.property)
  choose d h e using H
  refine ⟨∏ y, d y, ?_, ?_⟩
  · rw [map_prod]
    exact IsUnit.prod_iff.mpr fun i _ => h i
  · intro y hy
    rw [map_prod]
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨y, hy⟩))
      (e ⟨y, hy⟩)

include hU hx hs hmem ho hv in
theorem exists_section_external_units (hi : ∀ y ∈ s, I.stalkIdeal y ≠ ⊥) :
    ∃ h : Γ(X, U), X.presheaf.germ U x hx h ∈ I.stalkIdeal x ∧ s ⊆ X.basicOpen h := by
  rcases s.eq_empty_or_nonempty with h | ⟨y, hy⟩
  · exact ⟨0, by rw [map_zero]; exact Ideal.zero_mem _, h ▸ Set.empty_subset _⟩
  let f := X.presheaf.germ U x hx
  let L := (I.stalkIdeal x).comap f.hom
  have H (z : X) (hz : z ∈ s) : ∃ c ∈ L, z ∈ X.basicOpen c := by
    let := hv z hz
    obtain ⟨d, hd, e⟩ := exists_section_external_ideal hU x hx z (hmem hz) (ho z hz) _ (hi z hz)
    obtain ⟨c, hc, he⟩ := exists_clear_stalkIdeal hU I z (hmem hz) e
    refine ⟨c, ?_, hc⟩
    have h := (I.stalkIdeal x).mul_mem_left (↑hd.unit⁻¹)
      (I.germ_mem_stalkIdeal ⟨U, hU⟩ hx he)
    rw [map_mul, ← mul_assoc, show (↑hd.unit⁻¹) * f d = 1 from hd.unit.inv_mul, one_mul] at h
    exact h
  let P := (hU.primeIdealOf ⟨y, hmem hy⟩).asIdeal
  have hn : ¬ L ≤ P := by
    obtain ⟨d, hd, e⟩ := H y hy
    exact fun h => (hU.mem_basicOpen_iff_notMem_primeIdealOf _ d).mp e (h hd)
  obtain ⟨h, hh, _, e⟩ := exists_basicOpen_avoiding hU s hs hmem L P hn H
  exact ⟨h, hh, e⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
