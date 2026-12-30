/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Henselian
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.UnitCriterion
public import Nyll.ProCGroups.Topologies.QuotientComparison

/-! # Ray reduction on arithmetic curves and their henselian classes

A modulus supported on the boundary may prescribe arbitrary orders
at the missing primes and any subset of the real places. Its congruence
relations can be represented by henselian idèles satisfying those same
conditions.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))


open RayClass

variable (m : Modulus K) (hm : ∀ v ∈ U, m.finitePart v = 0)

local notation "I" => IdeleGroup K
local notation "C" => Classes K U
local notation "H" => henselianClasses K U
local notation "q" => ContinuousMonoidHom.toMonoidHom (fromIdeleClass K U)

include hm in
theorem interiorUnitClasses_le_ray :
    interiorUnitClasses K U ≤ m.congruenceSubgroup := by
  classical
  have h : m ≤ Modulus.narrowOfFinite m.finitePart :=
    ⟨le_rfl, fun _ _ => Finset.mem_univ _⟩
  exact (interiorUnitClasses_le_finiteRayUnits K U _ hm).trans
    ((finiteRayUnits_le_narrow K m.finitePart).trans (Modulus.congruenceSubgroup_antitone h))

/-- Reduction of a complete curve class at a modulus supported on the boundary. -/
def boundaryReduction : C →ₜ* RayClassGroup m where
  toMonoidHom := QuotientGroup.map _ _ (MonoidHom.id _) (interiorUnitClasses_le_ray K U m hm)
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk (interiorUnitClasses K U)).continuous_iff.mpr
      (QuotientGroup.continuous_mk (N := m.congruenceSubgroup))

@[simp]
theorem boundaryReduction_fromIdeleClass (a : IdeleClassGroup K) :
    boundaryReduction K U m hm (fromIdeleClass K U a) = QuotientGroup.mk a := rfl

@[simp]
theorem boundaryReduction_fromIdele (a : I) :
    boundaryReduction K U m hm (fromIdele K U a) =
      QuotientGroup.mk (IdeleGroup.toStandardClass K a) := rfl

theorem surjective_boundaryReduction : Function.Surjective (boundaryReduction K U m hm) := by
  intro b
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ b
  exact ⟨fromIdeleClass K U a, rfl⟩

theorem isQuotientMap_boundaryReduction : IsQuotientMap (boundaryReduction K U m hm) := by
  have := QuotientGroup.discreteTopology (isOpen_congruenceSubgroup m)
  exact (show IsOpenMap (boundaryReduction K U m hm) from fun _ _ =>
    isOpen_discrete _).isQuotientMap (boundaryReduction K U m hm).continuous
      (surjective_boundaryReduction K U m hm)

theorem boundaryReduction_ker :
    (boundaryReduction K U m hm).toMonoidHom.ker = m.congruenceSubgroup.map q := by
  apply Subgroup.comap_injective (f := q) (surjective_fromIdeleClass K U)
  rw [Subgroup.comap_map_eq, fromIdeleClass_ker,
    sup_eq_left.mpr (interiorUnitClasses_le_ray K U m hm)]
  exact QuotientGroup.ker_mk' _

theorem map_rayCongruenceSubgroup :
    m.congruenceSubgroup.map q = m.ideleCongruenceSubgroup.map (fromIdele K U).toMonoidHom := by
  rw [Modulus.congruenceSubgroup, Subgroup.map_sup,
    ← IdeleGroup.toStandardClass_ker, Subgroup.map_ker_self, sup_bot_eq,
    Subgroup.map_map]
  rfl

/-- Congruence relations represented inside the henselian idèles. -/
def henselianRayRelations : Subgroup H :=
  (m.ideleCongruenceSubgroup.subgroupOf (henselianIdeles K U)).map
    (fromHenselianIdele K U).toMonoidHom

theorem comap_rayCongruenceSubgroup :
    (m.congruenceSubgroup.map q).comap (H).subtype = henselianRayRelations K U m := by
  rw [map_rayCongruenceSubgroup]
  ext a
  constructor
  · rintro ⟨b, hb, he⟩
    have hh := (fromIdele_mem_henselianClasses_iff K U b).mp (he.symm ▸ a.property)
    exact ⟨⟨b, hh⟩, hb, Subtype.ext he⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b.val, hb, rfl⟩

/-- Ray reduction on the henselian classes with the same local orders and signs. -/
def henselianBoundaryReduction : H →ₜ* RayClassGroup m where
  toMonoidHom := (boundaryReduction K U m hm).toMonoidHom.comp (H).subtype
  continuous_toFun := (boundaryReduction K U m hm).continuous.comp continuous_subtypeVal

@[simp]
theorem henselianBoundaryReduction_idele (a : henselianIdeles K U) :
    henselianBoundaryReduction K U m hm (fromHenselianIdele K U a) =
      QuotientGroup.mk (IdeleGroup.toStandardClass K a) := rfl

theorem henselianBoundaryReduction_ker :
    (henselianBoundaryReduction K U m hm).toMonoidHom.ker = henselianRayRelations K U m := by
  change ((boundaryReduction K U m hm).toMonoidHom.comp (H).subtype).ker = _
  rw [← MonoidHom.comap_ker, boundaryReduction_ker, comap_rayCongruenceSubgroup]

variable (hU : Uᶜ.Finite)

include hU in
theorem surjective_henselianBoundaryReduction :
    Function.Surjective (henselianBoundaryReduction K U m hm) := by
  have := QuotientGroup.discreteTopology (isOpen_congruenceSubgroup m)
  exact denseRange_discrete.mp ((surjective_boundaryReduction K U m hm).denseRange.comp
    (dense_henselianClasses K U hU).denseRange_subtypeVal (boundaryReduction K U m hm).continuous)

include hU in
theorem isQuotientMap_henselianBoundaryReduction :
    IsQuotientMap (henselianBoundaryReduction K U m hm) := by
  have := QuotientGroup.discreteTopology (isOpen_congruenceSubgroup m)
  exact (show IsOpenMap (henselianBoundaryReduction K U m hm) from fun _ _ =>
    isOpen_discrete _).isQuotientMap (henselianBoundaryReduction K U m hm).continuous
      (surjective_henselianBoundaryReduction K U m hm hU)

/-- Quotient by the actual henselian congruence idèles computes every ray class. -/
def henselianRayEquiv : (H ⧸ henselianRayRelations K U m) ≃ₜ* RayClassGroup m :=
  ProCGroups.quotientComparison (QuotientGroup.mk' _)
    (henselianBoundaryReduction K U m hm).toMonoidHom
    (QuotientGroup.isQuotientMap_mk _) (isQuotientMap_henselianBoundaryReduction K U m hm hU)
    ((QuotientGroup.ker_mk' _).trans (henselianBoundaryReduction_ker K U m hm).symm)

@[simp]
theorem henselianRayEquiv_mk (a : H) :
    henselianRayEquiv K U m hm hU (QuotientGroup.mk a) =
      henselianBoundaryReduction K U m hm a :=
  ProCGroups.quotientComparison_apply _ _ _ _ _ a

@[simp]
theorem henselianRayEquiv_symm_idele (a : henselianIdeles K U) :
    (henselianRayEquiv K U m hm hU).symm (QuotientGroup.mk (IdeleGroup.toStandardClass K a)) =
      QuotientGroup.mk (fromHenselianIdele K U a) :=
  (henselianRayEquiv K U m hm hU).symm_apply_eq.mpr
    (henselianRayEquiv_mk K U m hm hU (fromHenselianIdele K U a)).symm

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
