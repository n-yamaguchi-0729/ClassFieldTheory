/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.FinitePlaceArtinFiltration
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.AbelianLocalConductorComparison
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.FiniteArtin

/-! # Upper ramification on the generic fibre of an arithmetic curve -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open GlobalClassFieldTheory.Reciprocity GlobalClassFieldTheory.GlobalClassFields
open AlgebraicNumberTheory.Valuations LocalFieldTheory LocalClassFieldTheory
open RamificationTheory.LocalField ProCGroups.Abelian
open scoped ValuativeRel

local notation "Ω" => SeparableClosure K
local notation "G" => Gal(Ω/K)
local notation "B" => TopologicalAbelianization G
local notation "M" => TopologicalAbelianization.mk G

variable (v : HeightOneSpectrum (𝓞 K))

variable (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsGalois K E]

/-- Image in the finite Galois group of the upper ramification group
of the chosen completion at a finite place. -/
def upperImage (t : ℝ) : Subgroup Gal(E/K) :=
  let := NumberField.of_module_finite K E
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := E) v
  let U := LocalizedCompletion vK w
  let : Algebra vK.Completion U := finitePlaceLocalArtinLocalizedAlgebra v w
  let : FiniteDimensional vK.Completion U := finitePlaceLocalArtinFiniteDimensional v w
  let : IsGalois vK.Completion U := HilbertRamification.algebraicLocalization_isGalois vK w
  let : ValuativeRel vK.Completion := finitePlaceLocalArtinCompletionValuativeRel v
  let : IsNonarchimedeanLocalField vK.Completion :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  (localUpperRamificationGroup vK.Completion U t).map (finitePlaceLocalToGlobalMonoidHom v w)

omit [NumberField K] in
theorem abelianRestriction_mk (σ : G) :
    FunctionField.absoluteAbelianizedRestrictionOfEmbedding K E E.val (M σ) =
      Group.Abelianization.of (AlgEquiv.restrictNormalHom E σ) := by
  rw [show M σ = QuotientGroup.mk σ from rfl,
    FunctionField.absoluteAbelianizedRestrictionOfEmbedding_mk]
  congr 1
  apply AlgEquiv.ext
  intro x
  apply E.val.injective
  exact (FunctionField.embeddedFiniteRestriction_commutes K E E.val σ x).trans
    (AlgEquiv.restrictNormal_commutes σ E x).symm

/-- At every finite Galois level, including noncommutative levels,
the abelianized positive upper groups at depths at most one are
precisely the images of the principal units. -/
theorem upperImage_abelian (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    (upperImage K v E t).map Group.Abelianization.of =
      ((RayClass.localHigherUnitClassSubgroup v 1).map (absoluteArtin K).toMonoidHom).map
        (FunctionField.absoluteAbelianizedRestrictionOfEmbedding K E E.val) := by
  let := NumberField.of_module_finite K E
  let f := FunctionField.absoluteAbelianizedRestrictionOfEmbedding K E E.val
  let art := (absoluteGaloisGroupAbelianizationEquivSeparable K).toMulEquiv.toMonoidHom.comp
    (mathlibGlobalArtin K).toMonoidHom
  have he :=
    mathlibGlobalArtin_abelianizedRestriction_finitePlaceIdeleClass_fieldPrincipalUnits
      E.val v t ht.le
  have hu := finitePlaceFieldPrincipalUnits_map_eq_localHigherUnitGroup v 1
  rw [show ⌈t⌉₊ = 1 from
    le_antisymm (Nat.ceil_le.mpr (by simpa using ht')) (Nat.ceil_pos.mpr ht)] at he
  dsimp only at he hu
  erw [hu] at he
  rw [upperImage, Subgroup.map_map, ← he]
  change (ClassFieldTheory.rayLocalHigherUnitGroup v 1).map
    ((f.comp art).comp (IdeleGroup.finitePlaceIdeleClass v)) = _
  rw [← Subgroup.map_map]
  erw [← Subgroup.map_map _ f art]
  apply congrArg (fun S => Subgroup.map f S)
  apply Subgroup.ext
  intro z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x⁻¹, Subgroup.inv_mem _ hx, ?_⟩
    change absoluteArtin K x⁻¹ = art x
    rw [map_inv, absoluteArtin_mathlib, inv_inv]
    rfl
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x⁻¹, Subgroup.inv_mem _ hx, ?_⟩
    change art x⁻¹ = absoluteArtin K x
    rw [map_inv, absoluteArtin_mathlib]
    rfl

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
