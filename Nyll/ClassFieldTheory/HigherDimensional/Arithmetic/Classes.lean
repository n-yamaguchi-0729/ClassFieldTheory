/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.IdentityComponent
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.SinglePlace

/-! # Number-field idèle classes of an arithmetic curve

The interior is specified as a set of finite places. Only its local
units are removed. The archimedean components and the full multiplicative
groups at all missing finite places are retained.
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
local notation "C" => IdeleClassGroup K
local notation "V" => HeightOneSpectrum (𝓞 K)

/-- At infinity the component must be one, including at complex places. -/
def interiorUnits : Subgroup I :=
  IdeleGroup.partsSubgroup ⊥ FiniteIdeleGroup.integralSubgroup ⊓
    ⨅ v : V, ⨅ _ : v ∉ U, (IdeleGroup.finiteComponent v).ker

theorem mem_interiorUnits (a : I) :
    a ∈ interiorUnits K U ↔ IdeleGroup.infinitePart a = 1 ∧
      IdeleGroup.finiteCoordinates a ∈ FiniteIdeleGroup.integralSubgroup ∧
      ∀ v ∉ U, IdeleGroup.finiteComponent v a = 1 := by
  simp only [interiorUnits, Subgroup.mem_inf, IdeleGroup.mem_partsSubgroup, Subgroup.mem_bot,
    Subgroup.mem_iInf, MonoidHom.mem_ker, and_assoc]

theorem interiorUnits_mono {U W : Set V} (h : U ⊆ W) :
    interiorUnits K U ≤ interiorUnits K W := by
  intro a ha
  obtain ⟨hi, hf, hv⟩ := (mem_interiorUnits K U a).mp ha
  exact (mem_interiorUnits K W a).mpr ⟨hi, hf, fun v hn => hv v (mt (@h v) hn)⟩

theorem isCompact_interiorUnits : IsCompact (interiorUnits K U : Set I) := by
  change IsCompact ((IdeleGroup.partsSubgroup (K := K) ⊥
    FiniteIdeleGroup.integralSubgroup : Set I) ∩
    ((⨅ v : V, ⨅ _ : v ∉ U, (IdeleGroup.finiteComponent v).ker : Subgroup I) : Set I))
  apply IsCompact.inter_right
  · let S := ({1} : Set (InfiniteIdeleGroup K)) ×ˢ
      (FiniteIdeleGroup.integralSubgroup (K := K) : Set (FiniteIdeleGroup K))
    have hc : IsCompact S := isCompact_singleton.prod FiniteIdeleGroup.isCompact_integralSubgroup
    have he : (IdeleGroup.partsSubgroup (K := K) ⊥ FiniteIdeleGroup.integralSubgroup : Set I) =
        (fun a => IdeleGroup.ofComponents a.1 a.2) '' S := by
      ext a
      constructor
      · intro ha
        exact ⟨(_, _), ha, IdeleGroup.ofComponents_parts a⟩
      · rintro ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩
        rw [SetLike.mem_coe, IdeleGroup.mem_partsSubgroup, IdeleGroup.infinitePart_ofComponents,
          IdeleGroup.finiteCoordinates_ofComponents]
        exact ⟨hb, ht⟩
    rw [he]
    exact hc.image IdeleGroup.continuous_ofComponents
  · simp only [Subgroup.coe_iInf]
    refine isClosed_iInter fun v => isClosed_iInter fun _ => ?_
    exact isClosed_eq (IdeleGroup.finiteComponentContinuous v).continuous continuous_const

/-- The image of the interior finite units in the usual global idèle classes. -/
def interiorUnitClasses : Subgroup C :=
  (interiorUnits K U).map (IdeleGroup.toStandardClass K)

theorem isCompact_interiorUnitClasses : IsCompact (interiorUnitClasses K U : Set C) :=
  (isCompact_interiorUnits K U).image QuotientGroup.continuous_mk

/-- Arithmetic curve class group before passage to connected components. -/
abbrev Classes := C ⧸ interiorUnitClasses K U

/-- Quotient from the classical presentation. -/
def fromIdeleClass : C →ₜ* Classes K U where
  toMonoidHom := QuotientGroup.mk' _
  continuous_toFun := QuotientGroup.continuous_mk

theorem surjective_fromIdeleClass : Function.Surjective (fromIdeleClass K U) :=
  QuotientGroup.mk'_surjective _

theorem isOpenMap_fromIdeleClass : IsOpenMap (fromIdeleClass K U) :=
  QuotientGroup.isOpenMap_coe

theorem fromIdeleClass_ker : (fromIdeleClass K U).toMonoidHom.ker = interiorUnitClasses K U :=
  QuotientGroup.ker_mk' _

/-- The original idèle representative in the arithmetic curve group. -/
def fromIdele : I →ₜ* Classes K U where
  toMonoidHom := (fromIdeleClass K U).toMonoidHom.comp (IdeleGroup.toStandardClass K)
  continuous_toFun := (fromIdeleClass K U).continuous.comp QuotientGroup.continuous_mk

theorem surjective_fromIdele : Function.Surjective (fromIdele K U) :=
  (surjective_fromIdeleClass K U).comp (IdeleGroup.toStandardClass_surjective K)

theorem isOpenMap_fromIdele : IsOpenMap (fromIdele K U) :=
  (isOpenMap_fromIdeleClass K U).comp QuotientGroup.isOpenMap_coe

theorem fromIdele_ker :
    (fromIdele K U).toMonoidHom.ker = interiorUnits K U ⊔ IdeleGroup.principalSubgroup K := by
  change (fromIdeleClass K U).toMonoidHom.ker.comap (IdeleGroup.toStandardClass K) = _
  rw [fromIdeleClass_ker, interiorUnitClasses, Subgroup.comap_map_eq, IdeleGroup.toStandardClass,
    QuotientGroup.ker_mk']

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
