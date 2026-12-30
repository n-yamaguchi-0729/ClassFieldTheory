/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormExistence
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.FiniteAbelianClassFieldContainment

/-! # Galois groups and inclusions for the arithmetic existence theorem -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open GlobalClassFieldTheory.GlobalClassFields

variable {X : Scheme.{u}} [IsIntegral X]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]

local notation "U" => places K (Set.range j)
local notation "C" => Classes K U
local notation "Ω" => SeparableClosure K

variable (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [NumberField E]

local notation "d" => Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 E)))
local notation "i" => pullback.fst d j
local notation "f" => pullback.snd d j
local notation "h" => Eq.symm (pullback.condition («f» := d) (g := j))
local notation "q" => ContinuousMonoidHom.toMonoidHom (fromIdeleClass K U)
local notation "N" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom (push K E j i f h))

open GlobalClassFieldTheory.Reciprocity

local notation "p" => MonoidHom.comp (QuotientGroup.mk' N) q

omit [IsIntegral X] in
theorem normField_quotientMap : IsQuotientMap p :=
  normQuotient_quotientMap K E U _ (maps_places K E j i f h)

variable [IsAbelianGalois K E] [IsFiniteEtale (pullback.snd
    (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 E)))) j)]

theorem normField_ker : (p).ker = (arithmeticGlobalNormResidueMonoidHom K E).ker := by
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk',
    arithmeticGlobalNormResidueMonoidHom_ker]
  exact (norm_comap_iff_etale K j E).mpr inferInstance

theorem isQuotientMap_normResidue :
    IsQuotientMap (arithmeticGlobalNormResidueMonoidHom K E) :=
  (arithmeticGlobalNormResidueContinuousMulEquiv K E).toHomeomorph.isQuotientMap.comp
    (QuotientGroup.isQuotientMap_mk _)

/-- At an abelian finite étale level, identify the arithmetic curve
norm quotient with the Galois group of the actual number field. -/
def normFieldEquiv : (C ⧸ N) ≃ₜ* Gal(E/K) :=
  ProCGroups.quotientComparison (p) (arithmeticGlobalNormResidueMonoidHom K E)
    (normField_quotientMap K j E) (isQuotientMap_normResidue K E) (normField_ker K j E)

@[simp]
theorem normFieldEquiv_mk (a : IdeleClassGroup K) :
    normFieldEquiv K j E (QuotientGroup.mk (fromIdeleClass K U a)) =
      arithmeticGlobalNormResidueMonoidHom K E a :=
  ProCGroups.quotientComparison_apply (p) (arithmeticGlobalNormResidueMonoidHom K E)
    (normField_quotientMap K j E) (isQuotientMap_normResidue K E) (normField_ker K j E) a

@[simp]
theorem normFieldEquiv_symm_artin (a : IdeleClassGroup K) :
    (normFieldEquiv K j E).symm (arithmeticGlobalNormResidueMonoidHom K E a) =
      QuotientGroup.mk (fromIdeleClass K U a) :=
  (normFieldEquiv K j E).symm_apply_eq.mpr (normFieldEquiv_mk K j E a).symm

variable (T : IntermediateField K (SeparableClosure K)) [FiniteDimensional K T] [NumberField T]
    [IsAbelianGalois K T] [IsFiniteEtale (pullback.snd
    (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 T)))) j)]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 T)))
local notation "M" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom
  (push K T j (pullback.fst b j) (pullback.snd b j) (Eq.symm pullback.condition)))

theorem embedding_iff_norm_le : Nonempty (E →ₐ[K] T) ↔ M ≤ N := by
  rw [nonempty_algHom_iff_ideleClassNorm_range_le,
    ← Subgroup.comap_le_comap_of_surjective («f» := q) (surjective_fromIdeleClass K U),
    (norm_comap_iff_etale K j E).mpr inferInstance,
    (norm_comap_iff_etale K j T).mpr inferInstance]

theorem equiv_iff_norm_eq : Nonempty (E ≃ₐ[K] T) ↔ M = N := by
  rw [nonempty_algEquiv_iff_ideleClassNorm_range_eq,
    ← (Subgroup.comap_injective («f» := q) (surjective_fromIdeleClass K U)).eq_iff,
    (norm_comap_iff_etale K j E).mpr inferInstance,
    (norm_comap_iff_etale K j T).mpr inferInstance, eq_comm]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
