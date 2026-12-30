/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.PointedChart

/-! # Vanishing of scalar divisors on the affine base -/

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

variable (I : Ideal R)
local notation "F" => divisorSheaf η (J I)

open scoped nonZeroDivisors

/-- A congruence of fractions on the base gives a vanishing divisor
germ. We apply the affine chart calculation to the identity algebra. -/
theorem scalar_zero_of_fraction (a : Additive Kˣ) (x : PrimeSpectrum R)
    (b d : R) (hx : b * d ∉ x.asIdeal) (hm : b - d ∈ I)
    (he : a.toMul.val * algebraMap R K d = algebraMap R K b) :
    AgreeAtPoint F x (scalarDivisor η (J I) T a) 0 := by
  let f : chart R R ⟶ T := (baseObject_isTerminal X).from _
  have hf : f.left = 𝟙 X := (chart_hom_eq R f).trans (Spec.map_id _)
  apply AgreeAt.of_refinement f ((X).fromSpecResidueField x)
    (show (X).fromSpecResidueField x ≫ f.left = (X).fromSpecResidueField x by
      rw [hf, Category.comp_id])
  rw [scalarDivisor_map, map_zero]
  apply principal_agreeAtPoint_chart R R K K I (rationalSection η (chart R R) a) b d x hx
  · exact Ideal.mem_map_of_mem (algebraMap R R) hm
  · rw [fibreUnitsEquiv_scalar]
    exact he

/-- A local congruence unit determines the zero divisor germ. -/
theorem scalar_zero_of_local_unit (p : Ideal R) [p.IsPrime] (a : Additive Kˣ)
    [Algebra (Localization.AtPrime p) K] [IsScalarTower R (Localization.AtPrime p) K]
    (c : (Localization.AtPrime p)ˣ)
    (he : algebraMap (Localization.AtPrime p) K c.val = a.toMul.val)
    (hc : c.val - 1 ∈ I.map (algebraMap R (Localization.AtPrime p))) :
    AgreeAtPoint F (PrimeSpectrum.mk p inferInstance) (scalarDivisor η (J I) T a) 0 := by
  obtain ⟨b, d, hn, hm, h⟩ := exists_fraction_of_congruence_unit R I p c hc
  apply scalar_zero_of_fraction R K I a _ b d hn hm
  rw [← he, IsScalarTower.algebraMap_apply R (Localization.AtPrime p) K d,
    IsScalarTower.algebraMap_apply R (Localization.AtPrime p) K b, ← map_mul, h]

/-- A nonzero modulus has no generic support, so every scalar
represents zero at the generic point. -/
theorem scalar_zero_generic (hI : I ≠ ⊥) (a : Additive Kˣ) :
    AgreeAtPoint F (⊥ : PrimeSpectrum R) (scalarDivisor η (J I) T a) 0 := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨⟨b, d⟩, hd⟩ := IsLocalization.surj R⁰ a.toMul.val
  change a.toMul.val * algebraMap R K d.val = algebraMap R K b at hd
  have hd0 : d.val ≠ 0 := nonZeroDivisors.ne_zero d.property
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact (mul_ne_zero a.toMul.ne_zero
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hd0)) hd
  apply scalar_zero_of_fraction R K I a _ (b * c) (d.val * c)
  · exact mul_ne_zero (mul_ne_zero hb0 hc0) (mul_ne_zero hd0 hc0)
  · rw [← sub_mul]
    exact I.mul_mem_left _ hc
  · rw [map_mul, ← mul_assoc, hd, map_mul]

end HigherDimensionalClassFieldTheory.KatoSaito.Affine
