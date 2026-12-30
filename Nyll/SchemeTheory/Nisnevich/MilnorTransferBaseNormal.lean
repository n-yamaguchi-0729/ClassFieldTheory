/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferRamifiedPair
public import Mathlib.FieldTheory.Normal.Basic

/-!
# Normality and prime-degree norm maps under scalar extension

A primitive generator whose polynomial splits proves normality. This
applies to fields obtained by coprime base change, and to the residual
extension of a finite extension of discrete valuation rings of prime
degree.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Module IntermediateField Stacks.Chow

section Fields

variable {F E H L : Type u} [Field F] [Field E] [Field H] [Field L]
    [Algebra F E] [FiniteDimensional F E]

theorem normal_of_splits (b : PowerBasis F E)
    (hs : ((minpoly F b.gen).map (algebraMap F E)).Splits) : Normal F E := by
  refine normal_iff.mpr fun x => ⟨Algebra.IsIntegral.isIntegral _, ?_⟩
  refine splits_of_mem_adjoin F E (S := {b.gen}) ?_ ?_
  · rintro y (rfl : y = b.gen)
    exact ⟨b.isIntegral_gen, hs⟩
  · have ht : F⟮b.gen⟯ = ⊤ := by
      apply IntermediateField.eq_of_le_of_finrank_le le_top
      rw [finrank_top', adjoin.finrank b.isIntegral_gen, b.natDegree_minpoly, b.finrank]
    rw [ht]
    trivial

variable [Algebra F H] [Algebra H L] [FiniteDimensional H L]
    (ψ : E →+* L) (hc : (algebraMap H L).comp (algebraMap F H) = ψ.comp (algebraMap F E))
    (hr : finrank H L = finrank F E) {n : ℕ}

include hc hr

theorem fieldNorm_baseChange_one (hf : finrank F E = 1) (x : K E n) :
    map (algebraMap F H) n (fieldNorm F E n x) =
      fieldNorm H L n (map ψ n x) := by
  have hi : Function.Injective (map (algebraMap H L) n) := by
    intro a b h
    have ht := congrArg (fieldNorm H L n) h
    rw [fieldNorm_map, fieldNorm_map, hr, hf, Nat.cast_one, one_smul, one_smul] at ht
    exact ht
  apply hi
  rw [map_fieldNorm_of_degree_one (hr.trans hf), ← AddMonoidHom.comp_apply, ← map_comp, hc,
    map_comp, AddMonoidHom.comp_apply, map_fieldNorm_of_degree_one hf]

variable [hN : Normal F E] (hd : (finrank F E).Coprime (finrank F H))

include hd

omit [FiniteDimensional F E] in
theorem normal_compositum_coprime (b : PowerBasis F E) : Normal H L := by
  obtain ⟨c, hg⟩ := exists_powerBasis_coprime b hd ψ hc hr
  apply normal_of_splits c
  have hs := (hN.splits b.gen).map ψ
  rw [Polynomial.map_map, ← hc, ← Polynomial.map_map] at hs
  exact hs.of_dvd (((minpoly.monic b.isIntegral_gen).map _).map _).ne_zero
    (Polynomial.map_dvd _ (minpoly_dvd_map b _ c ψ hc hg))

theorem fieldNorm_baseChange_prime (hp : (finrank F E).Prime) (x : K E n) :
    map (algebraMap F H) n (fieldNorm F E n x) =
      fieldNorm H L n (map ψ n x) := by
  obtain ⟨b, hb⟩ := exists_transfer_of_prime hp
  obtain ⟨c, hg⟩ := exists_powerBasis_coprime b hd ψ hc hr
  have := normal_compositum_coprime ψ hc hr hd b
  have hp' : (finrank H L).Prime := hr.symm ▸ hp
  apply toMilnorRing_injective
  rw [toMilnorRing_map, toMilnorRing_fieldNorm, hb, toMilnorRing_fieldNorm, toMilnorRing_map,
    milnorKNormRing_eq_transfer c hp', transfer_baseChange_of_degree b _ c ψ hc hg hr]

end Fields

open IsLocalRing

variable (R S : Type u) {F E : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field F] [Field E] [Algebra R F] [Algebra S E] [IsFractionRing R F] [IsFractionRing S E]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra F E] [FiniteDimensional F E]
    [Algebra R E] [IsScalarTower R F E] [IsScalarTower R S E] [Module.Finite R S]

local notation "k" => ResidueField R
local notation "l" => ResidueField S

theorem normal_residue [hN : Normal F E] (hp : (finrank F E).Prime) :
    Normal k l := by
  have hd := local_degree R S F E
  rcases hp.eq_one_or_self_of_dvd _ (dvd_of_mul_left_eq _ hd) with hf | hf
  · have hb := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hf
    exact Normal.of_algEquiv (AlgEquiv.ofBijective (Algebra.ofId k l) hb)
  · have hp' : (finrank k l).Prime := hf.symm ▸ hp
    obtain ⟨c, _⟩ := exists_transfer_of_prime hp'
    obtain ⟨a, b, ha, hb⟩ := exists_integral_basis R S c hf
    apply normal_of_splits c
    rw [← minpoly_of_residue_generator R S c hf ha, residue_minpoly_eq_prod R S b hb]
    exact (Polynomial.Splits.prod fun _ _ => Polynomial.Splits.X_sub_C _).pow _

end AlgebraicGeometry.RingMilnor.BassTate
