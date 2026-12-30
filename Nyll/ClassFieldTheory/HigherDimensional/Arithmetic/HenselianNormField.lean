/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianNormExistence
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormField

/-! # Galois groups from arithmetic henselian norms

At a finite abelian étale level the comparison is given by the global
Artin map on henselian idèles. Inclusions and equality of norms detect
embeddings and isomorphisms of the corresponding extensions.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

variable {X : Scheme.{u}} [IsIntegral X]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]

local notation "U" => places K (Set.range j)
local notation "C" => Classes K U
local notation "H" => henselianClasses K U
local notation "Ω" => SeparableClosure K

variable (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [NumberField E]

local notation "d" => Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 E)))
local notation "i" => pullback.fst d j
local notation "f" => pullback.snd d j
local notation "h" => Eq.symm (pullback.condition («f» := d) (g := j))
local notation "N" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom (push K E j i f h))
local notation "Nₕ" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom
  (henselianNorm K E _ _ (maps_places K E j i f h)))

open GlobalClassFieldTheory.Reciprocity

variable [IsAbelianGalois K E] [IsFiniteEtale (pullback.snd
    (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 E)))) j)]

/-- Reciprocity on the quotient by henselian norms at a finite étale level. -/
def henselianNormFieldEquiv : (H ⧸ Nₕ) ≃ₜ* Gal(E/K) := by
  letI := integral_inverseImage K j E
  exact (henselianNormEquiv K E _ _ (maps_places K E j i f h)
    (finite_missing_places K j) (finite_missing_places E i)).trans (normFieldEquiv K j E)

@[simp]
theorem henselianNormFieldEquiv_mk (a : henselianIdeles K U) :
    henselianNormFieldEquiv K j E (QuotientGroup.mk (fromHenselianIdele K U a)) =
      arithmeticGlobalNormResidueMonoidHom K E (IdeleGroup.toStandardClass K a) :=
  normFieldEquiv_mk K j E (IdeleGroup.toStandardClass K a)

@[simp]
theorem henselianNormFieldEquiv_symm_artin (a : henselianIdeles K U) :
    (henselianNormFieldEquiv K j E).symm
      (arithmeticGlobalNormResidueMonoidHom K E (IdeleGroup.toStandardClass K a)) =
      QuotientGroup.mk (fromHenselianIdele K U a) :=
  (henselianNormFieldEquiv K j E).symm_apply_eq.mpr (henselianNormFieldEquiv_mk K j E a).symm

variable (T : IntermediateField K (SeparableClosure K)) [FiniteDimensional K T] [NumberField T]
    [IsAbelianGalois K T] [IsFiniteEtale (pullback.snd
    (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 T)))) j)]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 T)))
local notation "g" => maps_places K T j (pullback.fst b j)
  (pullback.snd b j) (Eq.symm pullback.condition)
local notation "M" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom (classNorm K T _ _ g))
local notation "Mₕ" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom
  (henselianNorm K T _ _ g))

theorem embedding_iff_henselianNorm_le : Nonempty (E →ₐ[K] T) ↔ Mₕ ≤ Nₕ := by
  rw [embedding_iff_norm_le K j E T, ← comap_inverseImage_norm K j T,
    ← comap_inverseImage_norm K j E]
  exact (ProCGroups.openSubgroup_comap_le_comap_iff (H).subtype
    (dense_henselianClasses K U (finite_missing_places K j)).denseRange_subtypeVal
    ⟨M, isOpen_classNorm_range K T _ _ g⟩
    ⟨N, isOpen_classNorm_range K E _ _ (maps_places K E j i f h)⟩).symm

theorem equiv_iff_henselianNorm_eq : Nonempty (E ≃ₐ[K] T) ↔ Mₕ = Nₕ := by
  rw [equiv_iff_norm_eq K j E T, le_antisymm_iff, le_antisymm_iff,
    ← embedding_iff_norm_le K j E T, ← embedding_iff_norm_le K j T E,
    embedding_iff_henselianNorm_le K j E T, embedding_iff_henselianNorm_le K j T E]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
