/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.RegularFraction
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineIdealSheaf

/-! # Arithmetic coefficients on affine étale charts -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Affine

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S]

/-- The affine étale test object attached to an étale algebra. -/
abbrev chart : (Spec (CommRingCat.of R)).Etale := by
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  exact Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R S)))

local notation "X" => Spec (CommRingCat.of R)
local notation "V" => chart R S
local notation "ι" => CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of S)))

/-- On the affine test object, the modulus is the extension of the
original ideal along the structural ring homomorphism. -/
theorem ideal_chart (I : Ideal R) :
    ((specIdealSheafOrderIso R I).ideal ⟨⊤, isAffineOpen_top X⟩).map (V).hom.appTop.hom =
      (I.map (algebraMap R S)).map ι := by
  rw [specIdealSheafOrderIso_apply, ideal_specIdealSheaf_top, Ideal.map_map, Ideal.map_map]
  exact congrArg (fun f => I.map (CommRingCat.Hom.hom f))
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R S))).symm

theorem mem_ideal_chart_iff (I : Ideal R) (b : S) :
    ι b ∈
        ((specIdealSheafOrderIso R I).ideal ⟨⊤, isAffineOpen_top X⟩).map (V).hom.appTop.hom ↔
      b ∈ I.map (algebraMap R S) := by
  rw [ideal_chart]
  have he : Function.Bijective ι :=
    (Scheme.ΓSpecIso (CommRingCat.of S)).symm.commRingCatIsoToRingEquiv.bijective
  rw [Ideal.mem_map_iff_of_surjective _ he.surjective]
  exact ⟨fun ⟨a, ha, e⟩ => (he.injective e) ▸ ha, fun h => ⟨b, h, rfl⟩⟩

variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap R K))

/-- The generic point of an affine integral scheme is schematically
dominant, in the model given by any fraction field. -/
theorem dominant_spec_fraction [IsDomain R] : IsSchemeTheoreticallyDominant η := by
  have : IsDominant η := by
    rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap (algebraMap R K))
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)]
    exact bot_le
  exact IsSchemeTheoreticallyDominant.of_isDominant _

end HigherDimensionalClassFieldTheory.KatoSaito.Affine
