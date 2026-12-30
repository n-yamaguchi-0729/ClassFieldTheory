/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ChartFibreRing

/-! # Principal divisors on étale charts in fraction-field coordinates -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Affine

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S]

local notation "X" => Spec (CommRingCat.of R)
local notation "V" => chart R S
local notation "ι" => CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of S)))

variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap R K))
variable [IsDomain R] [IsDomain S]
    (E : Type u) [Field E] [Algebra S E] [IsFractionRing S E]
    [Algebra R E] [IsScalarTower R S E] [Algebra K E] [IsScalarTower R K E]

attribute [local instance] dominant_spec_fraction

local notation "J" => specIdealSheafOrderIso R

/-- A fraction with invertible numerator and denominator at a point
and satisfying the congruence has zero class near that point. -/
theorem principal_agreeAtPoint_chart (I : Ideal R)
    (s : (rationalUnits η).obj.obj (op V)) (a b : S) (z : PrimeSpectrum S)
    (hz : a * b ∉ z.asIdeal) (hm : a - b ∈ I.map (algebraMap R S))
    (he : (fibreUnitsEquiv R S K E s).toMul.val * algebraMap S E b = algebraMap S E a) :
    AgreeAtPoint (divisorSheaf η (J I)) z ((principal η (J I)).hom.app (op V) s) 0 := by
  have : IsAffine (V).left := inferInstanceAs (IsAffine (Spec (.of S)))
  refine principal_agreeAtPoint_zero_of_fraction η (J I) s (ι a) (ι b) ?_ ?_ z ?_
  · rw [← map_sub]
    exact (mem_ideal_chart_iff R S I _).mpr hm
  · apply (fibreRingIso R S K E).commRingCatIsoToRingEquiv.injective
    change (fibreRingIso R S K E).hom.hom _ = (fibreRingIso R S K E).hom.hom _
    rw [map_mul, fibreRingIso_fst, fibreRingIso_fst, ← fibreUnitsEquiv_val]
    exact he
  · rw [← map_mul]
    change z ∈ (Spec (.of S)).basicOpen ((Scheme.ΓSpecIso (.of S)).inv (a * b))
    rw [basicOpen_eq_of_affine]
    exact (PrimeSpectrum.mem_basicOpen _ _).mpr hz

/-- A principal divisor vanishing on the whole test object is represented
by a congruence unit of the étale algebra. -/
theorem exists_unit_of_principal_eq_zero_chart (I : Ideal R)
    (s : (rationalUnits η).obj.obj (op V)) (hs : (principal η (J I)).hom.app (op V) s = 0) :
    ∃ b : Sˣ, (fibreUnitsEquiv R S K E s).toMul.val = algebraMap S E b.val ∧
      b.val - 1 ∈ I.map (algebraMap R S) := by
  have : IsAffine (V).left := inferInstanceAs (IsAffine (Spec (.of S)))
  obtain ⟨c, hc, hm⟩ := (principal_eq_zero_iff_affine η (J I) V s).mp hs
  let e := Units.mapEquiv (Scheme.ΓSpecIso (.of S)).symm.commRingCatIsoToRingEquiv.toMulEquiv
  obtain ⟨b, rfl⟩ := e.surjective c
  refine ⟨b, ?_, ?_⟩
  · change (pullback.fst (V).hom η).appTop (ι b.val) = fibreValue η V s at hc
    rw [fibreUnitsEquiv_val, ← hc, fibreRingIso_fst]
  · apply (mem_ideal_chart_iff R S I _).mp
    rw [map_sub, map_one]
    exact hm

end HigherDimensionalClassFieldTheory.KatoSaito.Affine
