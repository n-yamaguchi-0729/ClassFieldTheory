/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferRestriction
public import Nyll.SchemeTheory.Nisnevich.MilnorTameLow

/-!
# Norms of units in normal extensions of prime degree

The degree-zero comparison computes orders. The conjugate formulas in
degree one then compute the reduction of a unit norm as the ramification
index times the residue norm in additive notation.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open IsLocalRing DVR Module

section Units

variable {F E : Type u} [Field F] [Field E] (f : F →+* E)

theorem map_single (a : Fˣ) :
    map f 1 (ofUnits (Additive.ofMul a)) =
      ofUnits (Additive.ofMul (Units.map f.toMonoidHom a)) :=
  map_symbol f (fun _ => a)

theorem map_one_injective : Function.Injective (map f 1) := by
  intro x y he
  apply (unitsEquiv F).injective
  apply Additive.toMul.injective
  apply Units.ext
  apply f.injective
  have h := congrArg toUnits he
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, map_toUnits f,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at h
  exact congrArg (fun u : Additive Eˣ => (u.toMul : E)) h

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R F] [IsFractionRing R F] {π : R} (hπ : Irreducible π)

theorem reduce_unit (a : Rˣ) :
    tameResidue R F 1 (prepend (uniformizer F hπ)
      (ofUnits (Additive.ofMul (unitInField R F a)))) =
        ofUnits (Additive.ofMul (residueUnit R a)) := by
  change tameResidue R F 1 (prepend _ (symbol (fun _ => unitInField R F a))) = _
  rw [prepend_symbol]
  exact tameResidue_uniformizer F hπ (fun _ => a)

theorem residue_order_single (a : Fˣ) :
    intEquiv (ResidueField R) (tameResidue R F 0 (ofUnits (Additive.ofMul a))) = ord F hπ a := by
  rw [intEquiv_tameResidue F hπ]
  exact congrArg (fun z : Additive Fˣ => ord F hπ z.toMul)
    ((unitsEquiv F).apply_symm_apply (Additive.ofMul a))

end Units

variable (R S : Type u) {F E : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field F] [Field E] [Algebra R F] [Algebra S E] [IsFractionRing R F] [IsFractionRing S E]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra F E] [FiniteDimensional F E]
    [Algebra R E] [IsScalarTower R F E] [IsScalarTower R S E] [Module.Finite R S]

local notation "k" => ResidueField R
local notation "l" => ResidueField S
local notation "ι" => algebraMap F E
local notation "η" => algebraMap S E

local notation "e" => Ideal.ramificationIdx (maximalIdeal S) R
local notation "δ" => residueError R S F E

variable [Normal F E] (hp : (finrank F E).Prime) {π : R} (hπ : Irreducible π)
    {ρ : S} (hρ : Irreducible ρ)

local notation "N" => Units.map (Algebra.norm F : E →* F)

include hp

theorem ord_norm (a : Eˣ) : ord F hπ (N a) = finrank k l * ord E hρ a := by
  have he := (residueError_eq_zero_iff R S F E _).mp
    (residueError_zero R S hp (ofUnits (Additive.ofMul a)))
  have ht := congrArg (intEquiv k) he
  rw [fieldNorm_ofUnits, residue_order_single hπ, intEquiv_fieldNorm,
    residue_order_single hρ] at ht
  exact ht

theorem norm_is_unit (a : Sˣ) : ∃ v : Rˣ, N (unitInField S E a) = unitInField R F v := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨ρ, hρ⟩ := IsDiscreteValuationRing.exists_irreducible S
  let y := N (unitInField S E a)
  refine ⟨unitPart F hπ y, ?_⟩
  have he := unitPart_mul_pow F hπ (N (unitInField S E a))
  rw [ord_norm R S hp hπ hρ, ord_unit, mul_zero, zpow_zero, mul_one] at he
  exact he.symm

theorem reduce_norm_unit (a : Sˣ) (v : Rˣ)
    (hv : N (unitInField S E a) = unitInField R F v) :
    ofUnits (Additive.ofMul (residueUnit R v)) =
      e • fieldNorm k l 1 (ofUnits (Additive.ofMul (residueUnit S a))) := by
  obtain ⟨b, _⟩ := exists_transfer_of_prime hp
  obtain ⟨ρ, hρ⟩ := IsDiscreteValuationRing.exists_irreducible S
  let r := (tameResidue S E 1).comp (prepend (uniformizer E hρ))
  have hr (u : Sˣ) : r (ofUnits (Additive.ofMul (unitInField S E u))) =
      ofUnits (Additive.ofMul (residueUnit S u)) := reduce_unit hρ _
  have he := congrArg r (map_fieldNorm_conjugates b hp
    (ofUnits (Additive.ofMul (unitInField S E a))))
  let w := Units.map (algebraMap R S).toMonoidHom v
  have hw : Units.map (ι).toMonoidHom (unitInField R F v) = unitInField S E w := by
    apply Units.ext
    change ι (algebraMap R F v) = η (algebraMap R S v)
    rw [← IsScalarTower.algebraMap_apply R F E, ← IsScalarTower.algebraMap_apply R S E]
  have hv' : N (Additive.ofMul (unitInField S E a)).toMul = unitInField R F v := hv
  rw [fieldNorm_ofUnits, hv', map_single, hw, hr, map_nsmul, map_sum] at he
  apply map_one_injective (algebraMap k l)
  rw [map_nsmul, ← map_fieldNorm_residue_conjugates R S b hp, map_single]
  refine he.trans (congrArg (genMultiplicity b • ·) (Finset.sum_congr rfl ?_))
  intro σ _
  let u := Units.map (integralConjugate R S σ).toRingEquiv.toRingHom.toMonoidHom a
  have hu : Units.map σ.toRingHom.toMonoidHom (unitInField S E a) = unitInField S E u :=
    Units.ext (integralConjugate_apply R S σ a).symm
  rw [map_single, hu, hr, map_single]
  rfl

end AlgebraicGeometry.RingMilnor.BassTate
