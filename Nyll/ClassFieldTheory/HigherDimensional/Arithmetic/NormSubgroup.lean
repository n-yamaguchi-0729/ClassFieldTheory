/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Norm
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.UnitCriterion
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.NormLimitation
public import Nyll.ProCGroups.Topologies.QuotientComparison

/-! # Ordinary number field norms and norms of arithmetic curves -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (U : Set (HeightOneSpectrum (𝓞 K))) (V : Set (HeightOneSpectrum (𝓞 L)))
    (h : ∀ w ∈ V, finitePlaceBelow (K := K) w ∈ U)

local notation "C" => Classes K U
local notation "B" => Classes L V
local notation "N" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom (classNorm K L U V h))
local notation "I" => MonoidHom.range (ideleClassNorm K L)

open GlobalClassFieldTheory.GlobalClassFields

/-- Norm limitation gives openness without a normality assumption. -/
theorem isOpen_classNorm_range : IsOpen (N : Set C) := by
  rw [classNorm_range, Subgroup.coe_map]
  apply isOpenMap_fromIdeleClass K U
  rw [ideleClassNorm_range_eq_maximalAbelianSubfield]
  exact ideleClassNorm_range_isOpen

theorem component_le_norm : Subgroup.connectedComponentOfOne C ≤ N :=
  (OpenSubgroup.isClopen (⟨N, isOpen_classNorm_range K L U V h⟩ : OpenSubgroup C)
    ).connectedComponent_subset (N).one_mem

theorem classNorm_comap :
    (N).comap (fromIdeleClass K U).toMonoidHom = I ⊔ interiorUnitClasses K U := by
  rw [classNorm_range, Subgroup.comap_map_eq, fromIdeleClass_ker]

/-- Exactly when the classical norm group survives unchanged. -/
theorem classNorm_comap_eq_iff [IsAbelianGalois K L] :
    (N).comap (fromIdeleClass K U).toMonoidHom = I ↔
      ∀ v ∈ U, ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
        Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  rw [classNorm_comap, sup_eq_left, interiorUnitClasses_le_norm_iff]

local notation "q" =>
  MonoidHom.comp (QuotientGroup.mk' N) (ContinuousMonoidHom.toMonoidHom (fromIdeleClass K U))

theorem normQuotient_ker : (q).ker = I ⊔ interiorUnitClasses K U := by
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', classNorm_comap]

theorem normQuotient_quotientMap : IsQuotientMap q :=
  (QuotientGroup.isQuotientMap_mk N).comp
    ((isOpenMap_fromIdeleClass K U).isQuotientMap (fromIdeleClass K U).continuous
      (surjective_fromIdeleClass K U))

/-- In both directions, with the correction by interior units for
extensions ramified over the open. -/
def normEquiv : (IdeleClassGroup K ⧸ (I ⊔ interiorUnitClasses K U)) ≃ₜ* (C ⧸ N) :=
  ProCGroups.quotientComparison (QuotientGroup.mk' _) q
    (QuotientGroup.isQuotientMap_mk _) (normQuotient_quotientMap K L U V h)
    ((QuotientGroup.ker_mk' _).trans (normQuotient_ker K L U V h).symm)

@[simp]
theorem normEquiv_mk (a : IdeleClassGroup K) :
    normEquiv K L U V h (QuotientGroup.mk a) = QuotientGroup.mk (fromIdeleClass K U a) :=
  ProCGroups.quotientComparison_apply (QuotientGroup.mk' _) q
    (QuotientGroup.isQuotientMap_mk _) (normQuotient_quotientMap K L U V h)
    ((QuotientGroup.ker_mk' _).trans (normQuotient_ker K L U V h).symm) a

@[simp]
theorem normEquiv_symm_mk (a : IdeleClassGroup K) :
    (normEquiv K L U V h).symm (QuotientGroup.mk (fromIdeleClass K U a)) =
      QuotientGroup.mk a :=
  (normEquiv K L U V h).symm_apply_eq.mpr (normEquiv_mk K L U V h a).symm

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
