/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferRamification

/-!
# Local maps on the affine line under a field extension

For an irreducible factor of the extended polynomial we construct the
maps on the two local rings and the two residue fields. A factor of
multiplicity `m` has ramification index `m`.
-/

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

/-- Scalar extension on the rational function field. -/
def ratMap : R →+* S :=
  IsFractionRing.map (j := P) (Polynomial.map_injective φ φ.injective)

theorem ratMap_poly (x : Polynomial F) :
    ratMap φ (algebraMap (Polynomial F) R x) = algebraMap (Polynomial E) S (x.map φ) := by
  unfold ratMap IsFractionRing.map
  rw [IsLocalization.map_eq]
  rfl

variable {d e : ℕ} {p : MonicIrreducibleOfDegree F d} {q : MonicIrreducibleOfDegree E e}
    (h : poly q ∣ (poly p).map φ)

local notation "A" => Ideal.span ({poly p} : Set (Polynomial F))
local notation "B" => Ideal.span ({poly q} : Set (Polynomial E))
local notation "D" => Localization.AtPrime (A)
local notation "T" => Localization.AtPrime (B)

include h in
theorem span_comap_factor : A = (B).comap (P) := by
  apply (isMaximal_span_singleton_poly p).eq_of_le (Ideal.IsPrime.ne_top inferInstance)
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_span_singleton]
  exact h

/-- The induced embedding into the local ring at a factor. -/
def localMap : D →+* T :=
  Localization.localRingHom A B (P) (span_comap_factor φ h)

theorem localMap_isLocal : IsLocalHom (localMap φ h) :=
  Localization.isLocalHom_localRingHom _ _ _ _

theorem localMap_poly (x : Polynomial F) :
    localMap φ h (algebraMap (Polynomial F) D x) = algebraMap (Polynomial E) T (x.map φ) :=
  Localization.localRingHom_to_map _ _ _ _ _

theorem ratMap_localMap (x : D) :
    ratMap φ (algebraMap D R x) = algebraMap T S (localMap φ h x) := by
  have he : (ratMap φ).comp (algebraMap D R) = (algebraMap T S).comp (localMap φ h) := by
    apply IsLocalization.ringHom_ext (A).primeCompl
    apply RingHom.ext
    intro y
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      localMap_poly, ← IsScalarTower.algebraMap_apply (Polynomial F) D R,
      ← IsScalarTower.algebraMap_apply (Polynomial E) T S, ratMap_poly]
  exact DFunLike.congr_fun he x

/-- The induced map between the fields of the two polynomial quotients. -/
def factorMap : (Polynomial F ⧸ A) →+* (Polynomial E ⧸ B) :=
  Ideal.quotientMap B (P) (span_comap_factor φ h).le

theorem factorMap_poly (x : Polynomial F) :
    factorMap φ h (Ideal.Quotient.mk A x) = Ideal.Quotient.mk B (x.map φ) := rfl

attribute [local instance] localMap_isLocal

theorem factorMap_residue :
    ((quotientRingEquivResidueField B).symm.toRingHom).comp
      (ResidueField.map (localMap φ h)) =
        (factorMap φ h).comp (quotientRingEquivResidueField A).symm.toRingHom := by
  apply RingHom.ext
  intro y
  obtain ⟨z, rfl⟩ := (quotientRingEquivResidueField A).surjective y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  change (quotientRingEquivResidueField B).symm _ =
    factorMap φ h ((quotientRingEquivResidueField A).symm _)
  rw [RingEquiv.symm_apply_apply, factorMap_poly,
    ← residue_algebraMap_eq_quotientRingEquivResidueField,
    ResidueField.map_residue, localMap_poly, residue_algebraMap_eq_quotientRingEquivResidueField,
    RingEquiv.symm_apply_apply]

theorem localMap_maximalIdeal {m : ℕ} {b : Polynomial E}
    (hp : (poly p).map φ = poly q ^ m * b) (hb : ¬poly q ∣ b) :
    (maximalIdeal D).map (localMap φ h) = maximalIdeal T ^ m := by
  have hu : IsUnit (algebraMap (Polynomial E) T b) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff T B b).mpr
      (Ideal.mem_primeCompl_iff.mpr (fun he => hb (Ideal.mem_span_singleton.mp he)))
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Localization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
    Ideal.map_span, Set.image_singleton, localMap_poly, hp, map_mul, map_pow,
    Ideal.span_singleton_mul_right_unit hu, Ideal.span_singleton_pow]

end AlgebraicGeometry.RingMilnor.BassTate
