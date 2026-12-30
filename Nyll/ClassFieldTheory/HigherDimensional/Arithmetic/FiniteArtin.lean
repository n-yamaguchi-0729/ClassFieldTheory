/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Reciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.UnitCriterion

/-! # The arithmetic generic kernel tested by finite abelian extensions -/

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

open GlobalClassFieldTheory.Reciprocity ProCGroups.Abelian

local notation "G" => TopologicalAbelianization Gal(SeparableClosure K / K)

local notation "Ω" => SeparableClosure K

variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L] [Algebra L (SeparableClosure K)] [IsScalarTower K L (SeparableClosure K)]

/-- Restricting a lift of an arithmetic Artin value to a finite abelian
extension gives the original finite norm-residue symbol. -/
theorem absoluteArtin_restrict (a : C) (σ : Gal(Ω/K))
    (h : TopologicalAbelianization.mk _ σ = absoluteArtin K a) :
    AlgEquiv.restrictNormalHom L σ = arithmeticGlobalNormResidueMonoidHom K L a := by
  let i := IsScalarTower.toAlgHom K L Ω
  let e := i.equivFieldRange
  let : FiniteDimensional K i.fieldRange := e.toLinearEquiv.finiteDimensional
  let : IsAbelianGalois K i.fieldRange := IsAbelianGalois.of_algHom e.symm.toAlgHom
  have hi := finiteAbelianIntermediateField_le_maximalAbelianExtension K i.fieldRange
  let j : L →ₐ[K] maximalAbelianExtension K :=
    i.codRestrict (maximalAbelianExtension K).toSubalgebra
      (fun x => hi (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩))
  let : Algebra L (maximalAbelianExtension K) := j.toAlgebra
  have : IsScalarTower K L (maximalAbelianExtension K) :=
    IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  have : IsScalarTower L (maximalAbelianExtension K) Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hs : AlgEquiv.restrictNormalHom (maximalAbelianExtension K) σ =
      (maximalAbelianGlobalArtin K a)⁻¹ :=
    (absoluteAbelianizationMulEquivMaximalAbelianGalois_mk K σ).symm.trans
      ((congrArg (absoluteTopologicalAbelianizationEquivMaximalAbelianGalois K) h).trans
        (absoluteArtin_maximal K a))
  obtain ⟨x, rfl⟩ := IdeleGroup.toStandardClass_surjective K a
  rw [IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply L (maximalAbelianExtension K) σ, hs,
    map_inv, maximalAbelianGlobalArtin_mk,
    restrictNormalHom_infiniteGlobalArtinMonoidHom_of_scalarTower K L (maximalAbelianExtension K) x,
    arithmeticGlobalNormResidueMonoidHom_apply, globalNormResidueMonoidHom_mk]

/-- The inverse image of the interior unit subgroup before abelianization. -/
def unitKernel : Subgroup Gal(Ω/K) :=
  (unitImage K U).comap (TopologicalAbelianization.mk _)

theorem unitKernel_le_iff :
    unitKernel K U ≤ (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L).ker ↔
      ∀ v ∈ U, ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
        Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  rw [← interiorUnitClasses_le_norm_iff, ← arithmeticGlobalNormResidueMonoidHom_ker]
  constructor
  · intro h a ha
    obtain ⟨σ, hs⟩ := TopologicalAbelianization.surjective_mk _ (absoluteArtin K a)
    rw [MonoidHom.mem_ker, ← absoluteArtin_restrict K L a σ hs]
    exact h (show σ ∈ unitKernel K U from ⟨a, ha, hs.symm⟩)
  · rintro h σ ⟨a, ha, he⟩
    rw [MonoidHom.mem_ker, absoluteArtin_restrict K L a σ he.symm]
    exact h ha

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
