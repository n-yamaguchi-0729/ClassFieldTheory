/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.OpenResidue
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.BaseFractions

/-! # Affine tests for divisor germs on a non-affine scheme -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.OpenBase

attribute [local instance] Scheme.smallNisnevichGrothendieck

open Stacks.EtaleCohomology (smallEtaleBaseChange)

variable {X : Scheme.{u}} (R : Type u) [CommRing R] [IsDedekindDomain R]
    (j : Spec (.of R) ⟶ X) [IsOpenImmersion j]

variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap R K))
local notation "J" => specIdealSheafOrderIso R

attribute [local instance] Affine.dominant_spec_fraction

variable [IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ j)]
    [QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ j)]
    (I : X.IdealSheafData) (A : Ideal R) (hA : A ≠ ⊥) (hI : I.comap j = specIdealSheafOrderIso R A)
    (p : Ideal R) [p.IsMaximal] (hp : p ≠ ⊥)

local notation "z" => PrimeSpectrum.mk p inferInstance
local notation "P" => scalarDivisor (η ≫ j) I (baseObject X)
local notation "F" => divisorSheaf (η ≫ j) I

include hA hI hp in
/-- Work over an affine open around the given closed point. The ambient
divisor need not admit a global rational representative. -/
theorem exists_representative (D : globalDivisors (η ≫ j) I) :
    ∃ a : Additive Kˣ, AgreeAtPoint F (j z) D (P a) := by
  let χ := algebraMap R p.ResidueField
  let x := Spec.map (CommRingCat.ofHom χ) ≫ j
  obtain ⟨W, r, y, s, hy, hs⟩ := exists_lift_at_fieldPoint (principal (η ≫ j) I) x D
  obtain ⟨S, _, _, _, _, f, σ, hσ⟩ := exists_pointed_chart_over_open R j χ r y hy
  obtain ⟨_, _⟩ := Affine.exists_compatible_fraction_field R K S
  let V := Affine.chart R S
  let t := (rationalUnits (η ≫ j)).obj.map f.op s
  obtain ⟨a, ha⟩ := Affine.exists_scalar_on_chart R S K (FractionRing S) A hA p hp σ hσ
    (units j η V t)
  refine ⟨a, (agreeAtPoint_iff_affine j z («F» := F) _ _).mpr ?_⟩
  have he : Spec.map (CommRingCat.ofHom σ) ≫ (f ≫ r).left = x := by
    rw [over_base_left]
    change Spec.map (CommRingCat.ofHom σ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ j = x
    rw [← Category.assoc, ← Spec.map_comp]
    exact congrArg (fun k : R →+* p.ResidueField => Spec.map (CommRingCat.ofHom k) ≫ j) hσ
  apply AgreeAt.of_refinement (f ≫ r) _ he
  rw [scalarDivisor_map, op_comp, (divisorSheaf (η ≫ j) I).obj.map_comp,
    ConcreteCategory.comp_apply, ← hs, ← NatTrans.naturality_apply (principal (η ≫ j) I).hom]
  apply agreeAt_scalar_of_open j η I (V := V) _ t
  rw [hI]
  exact ha

include hA hI hp in
/-- Vanishing is detected precisely by the congruence subgroup of the local ring. -/
theorem scalar_zero_iff_local_unit
    [Algebra (Localization.AtPrime p) K] [IsScalarTower R (Localization.AtPrime p) K]
    [IsFractionRing (Localization.AtPrime p) K] (a : Additive Kˣ) :
    AgreeAtPoint F (j z) (P a) 0 ↔
      ∃ c : (Localization.AtPrime p)ˣ,
        algebraMap (Localization.AtPrime p) K c.val = a.toMul.val ∧
        c.val - 1 ∈ A.map (algebraMap R (Localization.AtPrime p)) := by
  refine (agreeAtPoint_iff_affine j z («F» := F) _ _).trans ?_
  refine (agreeAt_scalar_zero_iff j η I _ a).trans ?_
  rw [hI]
  refine (Affine.agreeAtPoint_iff_residue R z _ _).symm.trans ?_
  constructor
  · exact Affine.local_unit_of_scalar_zero_at_closedPoint R K A hA p hp a
  · rintro ⟨c, he, hc⟩
    exact Affine.scalar_zero_of_local_unit R K A p a c he hc

end HigherDimensionalClassFieldTheory.KatoSaito.OpenBase
