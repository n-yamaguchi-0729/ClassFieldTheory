/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Coordinates
public import Nyll.ProCGroups.Topologies.QuotientComparison

/-! # The local presentation and the global idèle class presentation -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))

local notation "I" => IdeleGroup K
local notation "C" => IdeleClassGroup K
local notation "V" => HeightOneSpectrum (𝓞 K)

/-- The diagonal relation includes both the finite divisor and the
boundary values of the very same field element. -/
def principalCoordinates : Subgroup (Coordinates K U) :=
  (IdeleGroup.principalSubgroup K).map (coordinates K U).toMonoidHom

/-- Local idèle group modulo the principal relations, with its quotient topology. -/
abbrev LocalClasses := Coordinates K U ⧸ principalCoordinates K U

/-- Evaluation of an idèle in the local presentation. -/
def toLocalClasses : I →* LocalClasses K U :=
  (QuotientGroup.mk' (principalCoordinates K U)).comp (coordinates K U).toMonoidHom

theorem toLocalClasses_ker : (toLocalClasses K U).ker = (fromIdele K U).toMonoidHom.ker := by
  change (QuotientGroup.mk' (principalCoordinates K U)).ker.comap
    (coordinates K U).toMonoidHom = _
  rw [QuotientGroup.ker_mk', principalCoordinates, Subgroup.comap_map_eq, coordinates_ker,
    fromIdele_ker, sup_comm]

theorem isQuotientMap_toLocalClasses (hU : Uᶜ.Finite) : IsQuotientMap (toLocalClasses K U) :=
  (QuotientGroup.isQuotientMap_mk (principalCoordinates K U)).comp
    (isQuotientMap_coordinates K U hU)

/-- The two-way comparison includes all archimedean and boundary coordinates. -/
def localEquiv (hU : Uᶜ.Finite) : LocalClasses K U ≃ₜ* Classes K U :=
  ProCGroups.quotientComparison _ _ (isQuotientMap_toLocalClasses K U hU)
    ((isOpenMap_fromIdele K U).isQuotientMap (fromIdele K U).continuous
      (surjective_fromIdele K U)) (toLocalClasses_ker K U)

@[simp]
theorem localEquiv_mk (hU : Uᶜ.Finite) (a : I) :
    localEquiv K U hU (QuotientGroup.mk (coordinates K U a)) = fromIdele K U a :=
  ProCGroups.quotientComparison_apply (toLocalClasses K U) (fromIdele K U).toMonoidHom
    (isQuotientMap_toLocalClasses K U hU)
    ((isOpenMap_fromIdele K U).isQuotientMap (fromIdele K U).continuous
      (surjective_fromIdele K U)) (toLocalClasses_ker K U) a

theorem localEquiv_apply (hU : Uᶜ.Finite) (a : Coordinates K U) :
    localEquiv K U hU (QuotientGroup.mk a) = fromIdele K U (coordinateSection K U hU a) := by
  rw [← localEquiv_mk K U hU, coordinates_section]

@[simp]
theorem localEquiv_symm_fromIdele (hU : Uᶜ.Finite) (a : I) :
    (localEquiv K U hU).symm (fromIdele K U a) = QuotientGroup.mk (coordinates K U a) :=
  (localEquiv K U hU).symm_apply_eq.mpr (localEquiv_mk K U hU a).symm

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
