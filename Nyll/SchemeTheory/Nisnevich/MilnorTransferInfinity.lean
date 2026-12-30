/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferPolynomial

/-! # Extension of scalars and the residue at infinity -/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open IsLocalRing Stacks.Chow Stacks.Chow.MonicIrreducibleOfDegree

attribute [local instance] Ideal.Quotient.field
  isDiscreteValuationRing_localizationAtPrime_polynomial

variable {F E : Type u} [Field F] [Field E] (φ : F →+* E)

local notation "P" => Polynomial.mapRingHom φ
local notation "R" => RatFunc F
local notation "S" => RatFunc E

local notation "O" => localRingAtOrigin F
local notation "O'" => localRingAtOrigin E

theorem origin_comap :
    Ideal.span ({Polynomial.X} : Set (Polynomial F)) =
      (Ideal.span ({Polynomial.X} : Set (Polynomial E))).comap (P) := by
  apply (isMaximal_span_singleton_of_irreducible_polynomial Polynomial.irreducible_X).eq_of_le
    (Ideal.IsPrime.ne_top inferInstance)
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Polynomial.coe_mapRingHom,
    Polynomial.map_X]
  exact Ideal.mem_span_singleton_self _

/-- Scalar extension on the local ring at the origin. -/
def originMap : O →+* O' :=
  Localization.localRingHom _ _ (P) (origin_comap φ)

local notation "f" => originMap φ

theorem originMap_isLocal : IsLocalHom (f) :=
  Localization.isLocalHom_localRingHom _ _ _ _

attribute [local instance] originMap_isLocal

theorem originMap_poly (x : Polynomial F) :
    (f) (algebraMap (Polynomial F) O x) = algebraMap (Polynomial E) O' (x.map φ) :=
  Localization.localRingHom_to_map _ _ _ _ _

theorem ratMap_originMap (x : O) :
    ratMap φ (algebraMap O R x) = algebraMap O' S ((f) x) := by
  have he : (ratMap φ).comp (algebraMap O R) = (algebraMap O' S).comp (f) := by
    apply IsLocalization.ringHom_ext
      (Ideal.span ({Polynomial.X} : Set (Polynomial F))).primeCompl
    apply RingHom.ext
    intro y
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      originMap_poly, ← IsScalarTower.algebraMap_apply (Polynomial F) O R,
      ← IsScalarTower.algebraMap_apply (Polynomial E) O' S, ratMap_poly]
  exact DFunLike.congr_fun he x

theorem origin_unramified : (maximalIdeal O).map (f) = maximalIdeal O' ^ 1 := by
  rw [pow_one, ← Localization.AtPrime.map_eq_maximalIdeal,
    ← Localization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
    Ideal.map_span, Set.image_singleton, originMap_poly, Polynomial.map_X]

theorem origin_residue_map :
    (residueFieldAtOriginEquiv E).symm.toRingHom.comp (ResidueField.map (f)) =
      φ.comp (residueFieldAtOriginEquiv F).symm.toRingHom := by
  apply RingHom.ext
  intro x
  obtain ⟨c, rfl⟩ := (residueFieldAtOriginEquiv F).surjective x
  change (residueFieldAtOriginEquiv E).symm (ResidueField.map (f)
    (residue O (algebraMap (Polynomial F) O (Polynomial.C c)))) =
      φ ((residueFieldAtOriginEquiv F).symm (residueFieldAtOriginEquiv F c))
  rw [RingEquiv.symm_apply_apply, ResidueField.map_residue, originMap_poly, Polynomial.map_C]
  exact (residueFieldAtOriginEquiv E).symm_apply_apply _

theorem inversion_ratMap :
    (projectiveLineChartInversion E).toRingHom.comp (ratMap φ) =
      (ratMap φ).comp (projectiveLineChartInversion F).toRingHom := by
  have he : ((projectiveLineChartInversion E).toRingHom.comp (ratMap φ)).comp
      (algebraMap (Polynomial F) R) =
      ((ratMap φ).comp (projectiveLineChartInversion F).toRingHom).comp
        (algebraMap (Polynomial F) R) := by
    apply Polynomial.ringHom_ext
    · intro c
      change projectiveLineChartInversion E
        (ratMap φ (algebraMap (Polynomial F) R (Polynomial.C c))) =
          ratMap φ (projectiveLineChartInversion F (algebraMap (Polynomial F) R (Polynomial.C c)))
      rw [ratMap_poly, Polynomial.map_C, projectiveLineChartInversion_C,
        projectiveLineChartInversion_C, ratMap_poly, Polynomial.map_C]
    · change projectiveLineChartInversion E
        (ratMap φ (algebraMap (Polynomial F) R Polynomial.X)) =
          ratMap φ (projectiveLineChartInversion F (algebraMap (Polynomial F) R Polynomial.X))
      rw [ratMap_poly, Polynomial.map_X, projectiveLineChartInversion_X,
        projectiveLineChartInversion_X, map_inv₀, ratMap_poly, Polynomial.map_X]
  exact IsFractionRing.ringHom_ext (A := Polynomial F) fun x => DFunLike.congr_fun he x

theorem infinityResidueRing_eq_graded (x : MilnorKRing R) :
    infinityResidueRing F x = milnorKRingMap (residueFieldAtOriginEquiv F).symm.toRingHom
      (gradedResidue R irreducible_algebraMap_X
        (milnorKRingMap (projectiveLineChartInversion F).toRingHom x)) := rfl

theorem infinityResidue_ratMap (x : MilnorKRing R) :
    infinityResidueRing E (milnorKRingMap (ratMap φ) x) =
      milnorKRingMap φ (infinityResidueRing F x) := by
  rw [infinityResidueRing_eq_graded, infinityResidueRing_eq_graded,
    milnorKRingMap_comp_apply, inversion_ratMap, ← milnorKRingMap_comp_apply,
    gradedResidue_map irreducible_algebraMap_X irreducible_algebraMap_X
      (f) (ratMap φ) (ratMap_originMap φ) (origin_unramified φ),
    one_smul, milnorKRingMap_comp_apply, origin_residue_map, milnorKRingMap_comp_apply]

end AlgebraicGeometry.RingMilnor.BassTate
