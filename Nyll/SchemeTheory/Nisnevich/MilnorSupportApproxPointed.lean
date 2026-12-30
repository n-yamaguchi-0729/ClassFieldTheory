/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportApproxPair

import Nyll.SchemeTheory.RingTheory.PointedDVR

/-! # Approximation on pointed unramified extensions of discrete valuation rings -/

public section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function IsLocalRing

variable {R S F E : Type u} [CommRing R] [CommRing S] [Field F] [Field E]
    [Algebra R F] [Algebra S E] (f : R →+* S) (g : F →+* E)
    (hc : ∀ a, g (algebraMap R F a) = algebraMap S E (f a)) (I : Ideal R)

include hc in
theorem map_fractionCongruence_le (n : ℕ) :
    (fractionCongruence F I n).map (RingMilnor.map g n) ≤
      fractionCongruence E (I.map f) n := by
  rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  have h : (algebraMap S E).comp f = g.comp (algebraMap R F) :=
    RingHom.ext fun x => (hc x).symm
  refine ⟨RingMilnor.map f n b,
    map_congruence_le I _ f Ideal.le_comap_map n ⟨b, hb, rfl⟩, ?_⟩
  exact DFunLike.congr_fun
    ((map_comp f (algebraMap S E) n).symm.trans ((congrArg (fun k => RingMilnor.map k n) h).trans
      (map_comp (algebraMap R F) g n))) b

namespace DVR

open IsDiscreteValuationRing HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R F]
    [IsDomain S] [IsDiscreteValuationRing S] [IsFractionRing S E] [IsLocalHom f]
    (hm : (maximalIdeal R).map f = maximalIdeal S) (hs : Surjective (ResidueField.map f))
    (hI : I ≠ ⊥) (hp : I ≠ ⊤)

local notation "G" => Units.map g.toMonoidHom

omit [IsDomain S] [IsDiscreteValuationRing S] in
include hc hI in
theorem principal_of_mapped (a : Fˣ) (ha : G a ∈ principal E (I.map f)) :
    a ∈ principal F I := by
  obtain ⟨b, hb, he⟩ := (mem_principal _ _ _).mp ha
  obtain ⟨u, hu, hu'⟩ := exists_congruent_of_map f g hc I hI a b he.symm hb
  exact (mem_principal _ _ _).mpr ⟨u, hu', hu⟩

include hc hm hs hI in
theorem exists_approx (x : Eˣ) : ∃ a : Fˣ, Approx (I.map f) g x a := by
  obtain ⟨a, b, he, hb⟩ := exists_fraction_mul_congruent f g hc hm hs I hI x
  refine ⟨a, (mem_principal _ _ _).mpr ⟨b, hb, ?_⟩⟩
  rw [Units.val_div_eq_div_val]
  exact (eq_div_iff (G a).ne_zero).mpr ((mul_comm _ _).trans he.symm)

include hI in
theorem depth_ne_bot : maximalIdeal R * I ≠ ⊥ := by
  obtain ⟨π, hπ⟩ := exists_irreducible R
  have hm' : maximalIdeal R ≠ ⊥ := by
    rw [(irreducible_iff_uniformizer _).mp hπ, Ne, Ideal.span_singleton_eq_bot]
    exact hπ.ne_zero
  exact mul_ne_zero hm' hI

omit [IsLocalHom f] in
include hm hp in
theorem map_proper : I.map f ≠ ⊤ := by
  have h : I.map f ≤ maximalIdeal S :=
    (Ideal.map_mono (le_maximalIdeal hp)).trans hm.le
  exact fun e => (maximalIdeal.isMaximal S).ne_top (top_unique (e ▸ h))

include hc hm hs hI hp in
theorem exists_pointedHom (n : ℕ) :
    ∃ m : K E n →+ (K F n ⧸ fractionCongruence F I n),
      ∀ (a : Fin n → Eˣ) (b : Fin n → Fˣ),
        (∀ i, Approx ((maximalIdeal R * I).map f) g (a i) (b i)) →
          m (symbol a) = QuotientAddGroup.mk' (fractionCongruence F I n) (symbol b) := by
  have hn := depth_ne_bot I hI
  have ht : maximalIdeal R * I ≠ ⊤ :=
    fun e => hp (top_unique (e ▸ (Ideal.mul_le_right : maximalIdeal R * I ≤ I)))
  exact exists_approximateHom g I _ (map_proper f _ hm ht)
    (exists_approx f g hc _ hm hs hn) hp (principal_of_mapped f g hc _ hn) n

end DVR

end AlgebraicGeometry.RingMilnor
