/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferUnit
import Nyll.ValuedFieldTheory.Valuation.LocalRingEquiv

/-!
# Reduction of the projected two-symbol to a uniformizer pair

For two entries, the second being a base uniformizer, the first may
be reduced to either a unit or a uniformizer. Unit norms and restriction
of base symbols handle the first case and all unramified extensions.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open IsLocalRing DVR Module Stacks.Chow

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

theorem residueError_map {n : ℕ} (x : K F (n + 1)) : δ n (map (ι) (n + 1) x) = 0 := by
  have hc (r : R) : ι (algebraMap R F r) = η (algebraMap R S r) := by
    rw [← IsScalarTower.algebraMap_apply R F E, ← IsScalarTower.algebraMap_apply R S E]
  have he : tameResidue S E n (map (ι) (n + 1) x) =
      e • map (algebraMap k l) n (tameResidue R F n x) :=
    DFunLike.congr_fun (tameResidue_naturality (ι) hc n) x
  rw [residueError_eq_zero_iff, fieldNorm_map, map_zsmul, he, map_nsmul, fieldNorm_map,
    natCast_zsmul, natCast_zsmul, ← mul_smul, local_degree R S F E]

variable [Normal F E] (hp : (finrank F E).Prime) {π : R} (hπ : Irreducible π)
    {ρ : S} (hρ : Irreducible ρ)

local notation "P" => uniformizer F hπ
local notation "Q" => uniformizer E hρ
local notation "Y" => map (ι) 1 (ofUnits (Additive.ofMul (uniformizer F hπ)))
local notation "N" => Units.map (Algebra.norm F : E →* F)
local notation "j" => Units.map (RingHom.toMonoidHom (algebraMap F E))

omit [Normal F E] [FiniteDimensional F E] in
theorem unit_pair_base (a : Rˣ) :
    tameResidue R F 1 (prepend (unitInField R F a) (ofUnits (Additive.ofMul (P)))) =
      -ofUnits (Additive.ofMul (residueUnit R a)) := by
  have he : tameResidue R F 0 (ofUnits (Additive.ofMul (P))) =
      symbol (fun _ : Fin 0 => (1 : (k)ˣ)) := by
    change tameResidue R F 0 (symbol (fun _ => (P))) = _
    rw [tameResidue_single F hπ, ord_uniformizer, one_smul]
  rw [tameResidue_prepend_unit, he, prepend_symbol]
  change -symbol (Fin.cons (residueUnit R a) _) = -symbol (fun _ : Fin 1 => residueUnit R a)
  congr 2
  funext i
  rw [Fin.eq_zero i, Fin.cons_zero]

omit [Normal F E] [FiniteDimensional F E] [Module.Finite R S] in
theorem unit_pair_upstairs (a : Sˣ) :
    tameResidue S E 1 (prepend (unitInField S E a) (Y)) =
      -(e • ofUnits (Additive.ofMul (residueUnit S a))) := by
  have hc (r : R) : ι (algebraMap R F r) = η (algebraMap R S r) := by
    rw [← IsScalarTower.algebraMap_apply R F E, ← IsScalarTower.algebraMap_apply R S E]
  have hd : tameResidue S E 0 (Y) =
      e • symbol (fun _ : Fin 0 => (1 : (l)ˣ)) := by
    have he : tameResidue S E 0 (Y) =
        e • map (algebraMap k l) 0 (tameResidue R F 0 (ofUnits (Additive.ofMul (P)))) :=
      DFunLike.congr_fun (tameResidue_naturality (ι) hc 0) (ofUnits (Additive.ofMul (P)))
    rw [he]
    change e • map _ 0 (tameResidue R F 0 (symbol (fun _ => (P)))) = _
    rw [tameResidue_single F hπ, ord_uniformizer, one_smul, map_symbol]
    exact congrArg (fun z => e • symbol z) (funext fun i => Fin.elim0 i)
  rw [tameResidue_prepend_unit, hd, map_nsmul, prepend_symbol]
  congr 2
  change symbol (Fin.cons (residueUnit S a) _) = symbol (fun _ : Fin 1 => residueUnit S a)
  congr 1
  funext i
  rw [Fin.eq_zero i, Fin.cons_zero]

include hp

theorem residueError_unit_pair (a : Sˣ) : δ 1 (prepend (unitInField S E a) (Y)) = 0 := by
  obtain ⟨v, hv⟩ := norm_is_unit R S hp a
  rw [residueError_eq_zero_iff, fieldNorm_prepend_map, hv, unit_pair_base, unit_pair_upstairs,
    map_neg, map_nsmul, reduce_norm_unit R S hp a v hv]

theorem residueError_pair_of_uniformizer (h : residueError R S F E 1
    (prepend (uniformizer E hρ)
      (map (algebraMap F E) 1 (ofUnits (Additive.ofMul (uniformizer F hπ))))) = 0)
    (a : Eˣ) : δ 1 (prepend a (Y)) = 0 := by
  rw [← unitPart_mul_pow E hρ a, prepend_mul, prepend_zpow, map_add, map_zsmul,
    residueError_unit_pair R S hp hπ, h, smul_zero, add_zero]

theorem residueError_pair_unramified (hu : Ideal.ramificationIdx (maximalIdeal S) R = 1)
    (a : Eˣ) : δ 1 (prepend a (Y)) = 0 := by
  have hi : Function.Injective (algebraMap R S) := by
    have := FaithfulSMul.of_field_isFractionRing R S F E
    exact FaithfulSMul.algebraMap_injective R S
  have ht : Irreducible (algebraMap R S π) := by
    have he := ValuationTheory.map_maximalIdeal_eq_pow_ramificationIdx hi
    rw [hu, pow_one, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hπ,
      Ideal.map_span, Set.image_singleton] at he
    exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr he.symm
  apply residueError_pair_of_uniformizer R S hp hπ ht
  have hj : uniformizer E ht = j (P) := by
    apply Units.ext
    change η (algebraMap R S π) = ι (algebraMap R F π)
    rw [← IsScalarTower.algebraMap_apply R F E, ← IsScalarTower.algebraMap_apply R S E]
  rw [hj, ← map_prepend, residueError_map]

end AlgebraicGeometry.RingMilnor.BassTate
