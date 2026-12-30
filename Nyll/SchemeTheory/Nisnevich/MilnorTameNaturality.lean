/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTameResidue
public import Mathlib.RingTheory.RamificationInertia.Ramification
import Nyll.ValuedFieldTheory.Valuation.LocalRingEquiv

/-! # Change of discrete valuation ring for tame residues

Under a local map of DVRs and a compatible embedding of their fraction
fields, residues commute with restriction up to multiplication by the
ramification index. No finiteness or separability assumption is needed.
-/

public section

universe u v

namespace AlgebraicGeometry.RingMilnor

open IsDiscreteValuationRing IsLocalRing DVR

variable {R S : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    {F E : Type v} [Field F] [Field E] [Algebra R F] [Algebra S E]
    [IsFractionRing R F] [IsFractionRing S E]
    (f : R →+* S) [IsLocalHom f] (g : F →+* E)
    (hc : ∀ a, g (algebraMap R F a) = algebraMap S E (f a))

local notation "U" => Units.map (RingHom.toMonoidHom f)
local notation "V" => Units.map (RingHom.toMonoidHom g)
local notation "W" => Units.map (RingHom.toMonoidHom (ResidueField.map f))

omit [IsLocalHom f] in
include hc in
/-- The image of a uniformizer has order the given ramification exponent. -/
theorem DVR.ord_map_uniformizer {π : R} {ρ : S} (hπ : Irreducible π) (hρ : Irreducible ρ)
    {e : ℕ} (he : (maximalIdeal R).map f = maximalIdeal S ^ e) :
    ord E hρ (V (uniformizer F hπ)) = e := by
  rw [(irreducible_iff_uniformizer _).mp hπ, (irreducible_iff_uniformizer _).mp hρ,
    Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton] at he
  obtain ⟨u, hu⟩ := he.symm
  have h : V (uniformizer F hπ) = unitInField S E u * uniformizer E hρ ^ (e : ℤ) := by
    apply Units.ext
    rw [zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
    change g (algebraMap R F π) = algebraMap S E (u : S) * algebraMap S E ρ ^ e
    rw [hc, ← hu, map_mul, map_pow, mul_comm]
  rw [h, ord, coordinates_assemble]
  rfl

include hc in
/-- Compatibility in terms of the ideal equation, which also covers
unramified local maps directly. -/
theorem tameResidue_naturality_of_map_eq_pow {e : ℕ}
    (he : (maximalIdeal R).map f = maximalIdeal S ^ e) (n : ℕ) :
    (tameResidue S E n).comp (map g (n + 1)) =
      e • (map (ResidueField.map f) n).comp (tameResidue R F n) := by
  obtain ⟨π, hπ⟩ := exists_irreducible R
  obtain ⟨ρ, hρ⟩ := exists_irreducible S
  have hU {m : ℕ} (a : Fin m → Rˣ) :
      V ∘ (unitInField R F ∘ a) = unitInField S E ∘ (U ∘ a) :=
    funext fun i => Units.ext (hc (a i))
  have hW (a : Fin n → Rˣ) :
      W ∘ (residueUnit R ∘ a) = residueUnit S ∘ (U ∘ a) :=
    funext fun i => Units.ext (ResidueField.map_residue f (a i))
  apply DVR.hom_ext_units_uniformizer F hπ
  · intro a
    rw [AddMonoidHom.comp_apply, map_symbol, hU, tameResidue_units,
      AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, tameResidue_units, map_zero, smul_zero]
  · intro a
    rw [AddMonoidHom.comp_apply, prepend_symbol, map_symbol, Fin.comp_cons, hU, ← prepend_symbol,
      tameResidue_prepend E hρ, DVR.ord_map_uniformizer f g hc hπ hρ he, natCast_zsmul,
      AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, tameResidue_uniformizer,
      map_symbol, hW]

/-- Unramified local maps preserve residues. -/
theorem tameResidue_naturality_of_unramified
    (hc : ∀ a, g (algebraMap R F a) = algebraMap S E (f a))
    (he : (maximalIdeal R).map f = maximalIdeal S) (n : ℕ) :
    (tameResidue S E n).comp (map g (n + 1)) =
      (map (ResidueField.map f) n).comp (tameResidue R F n) := by
  simpa only [one_smul] using tameResidue_naturality_of_map_eq_pow f g hc
    (e := 1) (he.trans (pow_one _).symm) n

/-- In the usual algebra notation the multiplying factor is the ramification index. -/
theorem tameResidue_naturality [Algebra R S] [IsLocalHom (algebraMap R S)]
    (hc : ∀ a, g (algebraMap R F a) = algebraMap S E (algebraMap R S a)) (n : ℕ) :
    (tameResidue S E n).comp (map g (n + 1)) =
      (maximalIdeal S).ramificationIdx R •
        (map (ResidueField.map (algebraMap R S)) n).comp (tameResidue R F n) := by
  have hi : Function.Injective (algebraMap R S) := by
    intro a b h
    apply IsFractionRing.injective R F
    apply g.injective
    rw [hc, hc, h]
  exact tameResidue_naturality_of_map_eq_pow _ g hc
    (ValuationTheory.map_maximalIdeal_eq_pow_ramificationIdx hi) n

end AlgebraicGeometry.RingMilnor
