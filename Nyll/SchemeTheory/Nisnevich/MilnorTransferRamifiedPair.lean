/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferRamifiedSign

/-!
# The norm–residue comparison on symbols linear in one generator

In the ramified case the sign computation identifies the two-symbol
formed by the upper and lower uniformizers. Together with the unit
calculation this proves the comparison on the subgroup generated
by symbols with all but the first entry in the base field.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open IsLocalRing DVR Module

section Pair

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    {π : R} (hπ : Irreducible π)

theorem tameResidue_pair_first (u : Rˣ) (m : ℕ) :
    (unitsEquiv (ResidueField R) (tameResidue R F 1 (prepend (uniformizer F hπ)
      (ofUnits (Additive.ofMul (unitInField R F u * uniformizer F hπ ^ m)))))).toMul =
      (-1 : (ResidueField R)ˣ) ^ m * residueUnit R u := by
  let v := unitInField R F u * uniformizer F hπ ^ m
  change (unitsEquiv _ (tameResidue R F 1 (prepend _ (symbol (fun _ => v))))).toMul = _
  have hv : ord F hπ v = m := by
    unfold v
    rw [ord, ← zpow_natCast, coordinates_assemble]
    rfl
  rw [prepend_symbol, tameResidue_pair F hπ, hv, ord_uniformizer, one_mul,
    zpow_natCast, angular_uniformizer, one_zpow, div_one, zpow_one]
  unfold v
  rw [map_mul, map_pow, angular_uniformizer, one_pow, mul_one, angular_unit]

theorem tameResidue_pair_second (v : Rˣ) :
    (unitsEquiv (ResidueField R) (tameResidue R F 1
      (prepend (unitInField R F v * uniformizer F hπ)
        (ofUnits (Additive.ofMul (uniformizer F hπ)))))).toMul =
      -1 / residueUnit R v := by
  change (unitsEquiv _
    (tameResidue R F 1 (prepend _ (symbol (fun _ => uniformizer F hπ))))).toMul = _
  rw [prepend_symbol, tameResidue_pair F hπ, ord_mul, ord_unit, ord_uniformizer, zero_add,
    one_mul, zpow_one, zpow_one, zpow_one, angular_uniformizer, mul_one, map_mul,
    angular_unit, angular_uniformizer, mul_one]

end Pair

theorem map_fieldNorm_of_degree_one {F E : Type u} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (h : finrank F E = 1) {n : ℕ} (x : K E n) :
    map (algebraMap F E) n (fieldNorm F E n x) = x := by
  have hb := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h
  have hi : (algebraMap F E).comp
      (RingEquiv.ofBijective (algebraMap F E) hb).symm.toRingHom = RingHom.id E :=
    RingHom.ext (RingEquiv.ofBijective (algebraMap F E) hb).apply_symm_apply
  rw [fieldNorm_of_bijective F E hb, ← AddMonoidHom.comp_apply, ← map_comp, hi, map_id]
  rfl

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

local notation "P" => uniformizer F hπ
local notation "Q" => uniformizer E hρ
local notation "Y" => map (ι) 1 (ofUnits (Additive.ofMul (uniformizer F hπ)))
local notation "N" => Units.map (Algebra.norm F : E →* F)
local notation "j" => Units.map (RingHom.toMonoidHom (algebraMap F E))

include hp

theorem residueError_ramified_pair (hf : finrank k l = 1) :
    δ 1 (prepend (Q) (Y)) = 0 := by
  obtain ⟨u, v, hu, hv⟩ := uniformizer_units R S hp hf hπ hρ
  have hs := uniformizer_unit_sign R S hp hf hπ hρ u v hu hv
  rw [residueError_eq_zero_iff, fieldNorm_prepend_map, hv, map_single, hu]
  apply map_one_injective (algebraMap k l)
  rw [map_fieldNorm_of_degree_one hf]
  apply (unitsEquiv l).injective
  apply Additive.toMul.injective
  have hm (x : K k 1) :
      (unitsEquiv l (map (algebraMap k l) 1 x)).toMul =
        Units.map (algebraMap k l).toMonoidHom (unitsEquiv k x).toMul :=
    congrArg Additive.toMul (DFunLike.congr_fun (map_toUnits (algebraMap k l)) x)
  have hn : Units.map (algebraMap k l).toMonoidHom (-1) = -1 :=
    Units.map_neg_one (algebraMap k l)
  rw [hm, tameResidue_pair_second, tameResidue_pair_first, map_div, hn]
  exact div_eq_iff_eq_mul.mpr hs.symm

theorem residueError_pair (a : Eˣ) : δ 1 (prepend a (Y)) = 0 := by
  have hd := local_degree R S F E
  rcases hp.eq_one_or_self_of_dvd _ (dvd_of_mul_left_eq _ hd) with hf | hf
  · obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible S
    exact residueError_pair_of_uniformizer R S hp hπ ht
      (residueError_ramified_pair R S hp hπ ht hf) a
  · have he : e = 1 := by
      rw [hf] at hd
      exact Nat.eq_of_mul_eq_mul_right hp.pos (hd.trans (one_mul _).symm)
    exact residueError_pair_unramified R S hp hπ he a

theorem residueError_of_linear {n : ℕ} {a : E} {x : K E (n + 1)}
    (hx : x ∈ linearSymbols F a n) : δ n x = 0 := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hc (r : R) : ι (algebraMap R F r) = η (algebraMap R S r) := by
    rw [← IsScalarTower.algebraMap_apply R F E, ← IsScalarTower.algebraMap_apply R S E]
  exact residueError_linear hc ht (residueError_zero R S hp) (residueError_pair R S hp ht) hx

end AlgebraicGeometry.RingMilnor.BassTate
