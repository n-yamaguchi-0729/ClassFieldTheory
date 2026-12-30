/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianClasses
public import Nyll.ProCGroups.Topologies.RestrictedQuotient

/-! # The quotient topology of the henselian curve class group

In either idèle presentation the kernel of the comparison with the
complete curve class group already consists of henselian elements.
Restricting the open quotient map preserves openness, so the henselian
presentation gives precisely the topology induced on its image.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))

local notation "I" => IdeleGroup K
local notation "V" => HeightOneSpectrum (𝓞 K)

/-- Quotient of the idèles whose omitted coordinates are algebraic. -/
def fromHenselianIdele : henselianIdeles K U →ₜ* henselianClasses K U where
  toMonoidHom := ProCGroups.restrictToImage (fromIdele K U).toMonoidHom (henselianIdeles K U)
  continuous_toFun := ((fromIdele K U).continuous.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_fromHenselianIdele (a : henselianIdeles K U) :
    (fromHenselianIdele K U a : Classes K U) = fromIdele K U a := rfl

theorem isOpenMap_fromHenselianIdele : IsOpenMap (fromHenselianIdele K U) :=
  ProCGroups.isOpenMap_restrictToImage (fromIdele K U).toMonoidHom (henselianIdeles K U)
    (isOpenMap_fromIdele K U) (fromIdele_ker_le_henselianIdeles K U)

theorem isQuotientMap_fromHenselianIdele : IsQuotientMap (fromHenselianIdele K U) :=
  ProCGroups.isQuotientMap_restrictToImage (fromIdele K U).toMonoidHom (henselianIdeles K U)
    (fromIdele K U).continuous (isOpenMap_fromIdele K U) (fromIdele_ker_le_henselianIdeles K U)

theorem fromHenselianIdele_ker :
    (fromHenselianIdele K U).toMonoidHom.ker =
      (interiorUnits K U ⊔ IdeleGroup.principalSubgroup K).subgroupOf (henselianIdeles K U) := by
  rw [← fromIdele_ker]
  ext a
  change fromHenselianIdele K U a = 1 ↔ (fromHenselianIdele K U a : Classes K U) = 1
  exact Subtype.val_injective.eq_iff.symm

/-- Classical idèle quotient with precisely the indicated restrictions. -/
def henselianIdeleEquiv :
    (henselianIdeles K U ⧸
      (interiorUnits K U ⊔ IdeleGroup.principalSubgroup K).subgroupOf (henselianIdeles K U)) ≃ₜ*
        henselianClasses K U :=
  ProCGroups.quotientComparison _ _ (QuotientGroup.isQuotientMap_mk _)
    (isQuotientMap_fromHenselianIdele K U)
    ((QuotientGroup.ker_mk' _).trans (fromHenselianIdele_ker K U).symm)

@[simp]
theorem henselianIdeleEquiv_mk (a : henselianIdeles K U) :
    henselianIdeleEquiv K U (QuotientGroup.mk a) = fromHenselianIdele K U a :=
  ProCGroups.quotientComparison_apply (QuotientGroup.mk' _) (fromHenselianIdele K U).toMonoidHom
    (QuotientGroup.isQuotientMap_mk _) (isQuotientMap_fromHenselianIdele K U)
    ((QuotientGroup.ker_mk' _).trans (fromHenselianIdele_ker K U).symm) a

theorem principalCoordinates_le_henselianCoordinates :
    principalCoordinates K U ≤ henselianCoordinates K U := by
  rintro _ ⟨x, hx, rfl⟩
  exact principal_le_henselianIdeles K U hx

variable (hU : Uᶜ.Finite)

/-- Map the tuple of algebraic local coordinates and a divisor to its class. -/
def fromHenselianCoordinates : henselianCoordinates K U →ₜ* henselianClasses K U where
  toMonoidHom := ((fromCoordinates K U hU).toMonoidHom.comp
    (henselianCoordinates K U).subtype).codRestrict _ fun c =>
      (fromCoordinates_mem_henselianClasses_iff K U hU c).mpr c.property
  continuous_toFun := ((fromCoordinates K U hU).continuous.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_fromHenselianCoordinates (c : henselianCoordinates K U) :
    (fromHenselianCoordinates K U hU c : Classes K U) = fromCoordinates K U hU c := rfl

theorem fromHenselianCoordinates_ker :
    (fromHenselianCoordinates K U hU).toMonoidHom.ker =
      (principalCoordinates K U).subgroupOf (henselianCoordinates K U) := by
  ext c
  change fromHenselianCoordinates K U hU c = 1 ↔ c.val ∈ principalCoordinates K U
  rw [← Subtype.val_inj, coe_fromHenselianCoordinates]
  change localEquiv K U hU (QuotientGroup.mk c.val) = 1 ↔ _
  rw [map_eq_one_iff _ (localEquiv K U hU).injective, QuotientGroup.eq_one_iff]

private def extractHenselian : henselianIdeles K U → henselianCoordinates K U :=
  fun a => ⟨coordinates K U a, a.property⟩

private theorem fromHenselianCoordinates_extract (a : henselianIdeles K U) :
    fromHenselianCoordinates K U hU (extractHenselian K U a) = fromHenselianIdele K U a :=
  Subtype.ext (fromCoordinates_apply K U hU a)

theorem isOpenMap_fromHenselianCoordinates : IsOpenMap (fromHenselianCoordinates K U hU) := by
  intro S hS
  have hc : Continuous (extractHenselian K U) :=
    ((coordinates K U).continuous.comp continuous_subtypeVal).subtype_mk _
  have he : fromHenselianCoordinates K U hU '' S =
      fromHenselianIdele K U '' (extractHenselian K U ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨c, hc', rfl⟩
      obtain ⟨a, ha⟩ := (isQuotientMap_coordinates K U hU).surjective c.val
      let t : henselianIdeles K U :=
        ⟨a, show coordinates K U a ∈ henselianCoordinates K U from ha.symm ▸ c.property⟩
      have ht : extractHenselian K U t = c := Subtype.ext ha
      refine ⟨t, show extractHenselian K U t ∈ S from ht.symm ▸ hc', ?_⟩
      rw [← fromHenselianCoordinates_extract K U hU, ht]
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ha, fromHenselianCoordinates_extract K U hU a⟩
  rw [he]
  exact isOpenMap_fromHenselianIdele K U _ (hS.preimage hc)

theorem isQuotientMap_fromHenselianCoordinates :
    IsQuotientMap (fromHenselianCoordinates K U hU) := by
  apply (isOpenMap_fromHenselianCoordinates K U hU).isQuotientMap
    (fromHenselianCoordinates K U hU).continuous
  intro x
  obtain ⟨a, rfl⟩ := (isQuotientMap_fromHenselianIdele K U).surjective x
  exact ⟨_, fromHenselianCoordinates_extract K U hU a⟩

/-- Kerz's henselian local presentation of a number-field curve with
its quotient topology, identified with its image in the complete group. -/
def henselianLocalEquiv :
    (henselianCoordinates K U ⧸
      (principalCoordinates K U).subgroupOf (henselianCoordinates K U)) ≃ₜ*
        henselianClasses K U :=
  ProCGroups.quotientComparison _ _ (QuotientGroup.isQuotientMap_mk _)
    (isQuotientMap_fromHenselianCoordinates K U hU)
    ((QuotientGroup.ker_mk' _).trans (fromHenselianCoordinates_ker K U hU).symm)

@[simp]
theorem henselianLocalEquiv_mk (c : henselianCoordinates K U) :
    henselianLocalEquiv K U hU (QuotientGroup.mk c) = fromHenselianCoordinates K U hU c :=
  ProCGroups.quotientComparison_apply (QuotientGroup.mk' _)
    (fromHenselianCoordinates K U hU).toMonoidHom (QuotientGroup.isQuotientMap_mk _)
    (isQuotientMap_fromHenselianCoordinates K U hU)
    ((QuotientGroup.ker_mk' _).trans (fromHenselianCoordinates_ker K U hU).symm) c

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
