/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.PointedChart

/-! # Local representatives of a divisor at closed points -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Affine

variable (R : Type u) [CommRing R] [IsDedekindDomain R]

local notation "X" => Spec (CommRingCat.of R)

local notation "T" => baseObject X
local notation "J" => specIdealSheafOrderIso R

variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap R K))

attribute [local instance] dominant_spec_fraction

variable (I : Ideal R) (hI : I ≠ ⊥)
    (p : Ideal R) [p.IsMaximal] (hp : p ≠ ⊥)

local notation "z" => PrimeSpectrum.mk p inferInstance

include hI hp in
/-- A global divisor is represented near each closed point by a scalar
in the original fraction field. No separable closure is involved. -/
theorem exists_scalar_at_closedPoint (D : globalDivisors η (J I)) :
    ∃ a : Additive Kˣ, AgreeAtPoint (divisorSheaf η (J I)) z D
      (scalarDivisor η (J I) T a) := by
  let χ := algebraMap R p.ResidueField
  let x := Spec.map (CommRingCat.ofHom χ)
  obtain ⟨W, r, y, s, hy, hs⟩ := exists_lift_at_fieldPoint (principal η (J I)) x D
  obtain ⟨S, _, _, _, _, f, σ, hσ⟩ := exists_pointed_chart R χ r y hy
  obtain ⟨_, _⟩ := exists_compatible_fraction_field R K S
  obtain ⟨a, ha⟩ := exists_scalar_on_chart R S K (FractionRing S) I hI p hp σ hσ
    ((rationalUnits η).obj.map f.op s)
  refine ⟨a, (agreeAtPoint_iff_residue R z _ _).mpr ?_⟩
  have he : Spec.map (CommRingCat.ofHom σ) ≫ (f ≫ r).left = x := by
    rw [chart_hom_eq]
    change Spec.map (CommRingCat.ofHom σ) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = x
    rw [← Spec.map_comp]
    exact congrArg (fun k : R →+* p.ResidueField => Spec.map (CommRingCat.ofHom k)) hσ
  apply AgreeAt.of_refinement (f ≫ r) _ he
  rw [scalarDivisor_map, op_comp, (divisorSheaf η (J I)).obj.map_comp,
    ConcreteCategory.comp_apply, ← hs, ← NatTrans.naturality_apply (principal η (J I)).hom]
  exact ha

include hI hp in
/-- Vanishing of a scalar divisor on a Nisnevich neighbourhood forces
the fraction to be a congruence unit of the base local ring. -/
theorem local_unit_of_scalar_zero_at_closedPoint
    [Algebra (Localization.AtPrime p) K] [IsScalarTower R (Localization.AtPrime p) K]
    [IsFractionRing (Localization.AtPrime p) K]
    (a : Additive Kˣ)
    (ha : AgreeAtPoint (divisorSheaf η (J I)) z (scalarDivisor η (J I) T a) 0) :
    ∃ c : (Localization.AtPrime p)ˣ,
      algebraMap (Localization.AtPrime p) K c.val = a.toMul.val ∧
      c.val - 1 ∈ I.map (algebraMap R (Localization.AtPrime p)) := by
  obtain ⟨W, r, y, hy, hr⟩ := (agreeAtPoint_iff_residue R z _ _).mp ha
  obtain ⟨S, _, _, _, _, f, σ, hσ⟩ :=
    exists_pointed_chart R (algebraMap R p.ResidueField) r y hy
  obtain ⟨_, _⟩ := exists_compatible_fraction_field R K S
  apply local_unit_of_scalar_zero R S K (FractionRing S) I hI p hp σ hσ a
  rw [← scalarDivisor_map η (J I) (f ≫ r), op_comp, (divisorSheaf η (J I)).obj.map_comp,
    ConcreteCategory.comp_apply, hr, map_zero, map_zero]

end HigherDimensionalClassFieldTheory.KatoSaito.Affine
