/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportApproxPointed

import Nyll.SchemeTheory.RingTheory.PointedDVR

/-! # Descent of integral congruence membership -/

public section

universe u

namespace AlgebraicGeometry.RingMilnor.DVR

open Function IsLocalRing HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable {R S F E : Type u} [CommRing R] [CommRing S] [Field F] [Field E]
    [Algebra R F] [Algebra S E] (f : R →+* S) (g : F →+* E)
    (hc : ∀ a, g (algebraMap R F a) = algebraMap S E (f a)) (I : Ideal R)

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R F]
    [IsDomain S] [IsDiscreteValuationRing S] [IsFractionRing S E] [IsLocalHom f]
    (hm : (maximalIdeal R).map f = maximalIdeal S) (hs : Surjective (ResidueField.map f))
    (hI : I ≠ ⊥) (hp : I ≠ ⊤)

local notation "G" => Units.map g.toMonoidHom
local notation "U" => unitInField R F
local notation "V" => unitInField S E
local notation "J" => Ideal.map f (maximalIdeal R * I)

include hc hm hs hI in
theorem exists_approx_unit (x : Sˣ) :
    ∃ a : Rˣ, Approx (J) g (V x) (U a) ∧ ((x : S) - 1 ∈ I.map f → (a : R) - 1 ∈ I) := by
  obtain ⟨a, b, he, hb⟩ :=
    exists_unit_mul_congruent f hm hs _ (depth_ne_bot I hI) x
  have h : Approx (J) g (V x) (U a) := by
    refine (mem_principal E (J) _).mpr ⟨b, hb, ?_⟩
    rw [Units.val_div_eq_div_val]
    apply (eq_div_iff (G (U a)).ne_zero).mpr
    change algebraMap S E (b : S) * g (algebraMap R F (a : R)) = algebraMap S E (x : S)
    rw [hc, he, map_mul, mul_comm]
  refine ⟨a, h, fun hx => ?_⟩
  have hv : V x ∈ principal E (I.map f) := (mem_principal _ _ _).mpr ⟨x, hx, rfl⟩
  have hw : V x / G (U a) ∈ principal E (I.map f) :=
    principal_mono E (Ideal.map_mono Ideal.mul_le_right) h
  have hu : G (U a) ∈ principal E (I.map f) := by
    rw [← div_div_cancel (V x) (G (U a))]
    exact (principal E _).div_mem hv hw
  obtain ⟨c, hc', he'⟩ := (mem_principal _ _ _).mp (principal_of_mapped f g hc I hI _ hu)
  exact (show c = a from Units.ext (IsFractionRing.injective R F he')) ▸ hc'

include hc hm hs hI hp in
theorem exists_congruence_retraction (n : ℕ) :
    ∃ m : K E n →+ (K F n ⧸ fractionCongruence F I n),
      m.comp (RingMilnor.map g n) = QuotientAddGroup.mk' (fractionCongruence F I n) ∧
      fractionCongruence E (I.map f) n ≤ m.ker := by
  obtain ⟨m, h⟩ := exists_pointedHom f g hc I hm hs hI hp n
  refine ⟨m, ?_, ?_⟩
  · apply RingMilnor.hom_ext
    intro a
    rw [AddMonoidHom.comp_apply, map_symbol]
    exact h _ a (fun i => approx_self g (J) _)
  rw [fractionCongruence, AddSubgroup.map_le_iff_le_comap, congruence_le_iff]
  intro a i hi
  rw [AddSubgroup.mem_comap, AddMonoidHom.mem_ker, map_symbol]
  choose b hb hu using fun j => exists_approx_unit f g hc I hm hs hI (a j)
  exact (h (V ∘ a) (U ∘ b) hb).trans (quotient_symbol_units F I b i (hu i hi))

include hc hm hs hI hp in
theorem map_mem_fractionCongruence_iff {n : ℕ} (a : K F n) :
    RingMilnor.map g n a ∈ fractionCongruence E (I.map f) n ↔
      a ∈ fractionCongruence F I n := by
  refine ⟨fun h => ?_, fun ha => map_fractionCongruence_le f g hc I n ⟨a, ha, rfl⟩⟩
  obtain ⟨m, he, hk⟩ := exists_congruence_retraction f g hc I hm hs hI hp n
  apply (QuotientAddGroup.eq_zero_iff _).mp
  exact (DFunLike.congr_fun he a).symm.trans (show m (RingMilnor.map g n a) = 0 from hk h)

end AlgebraicGeometry.RingMilnor.DVR
