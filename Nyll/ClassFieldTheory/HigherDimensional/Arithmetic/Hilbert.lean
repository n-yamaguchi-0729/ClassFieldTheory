/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Ordinary
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ArithmeticHilbertClassFieldReciprocity

/-! # Arithmetic classes and the two actual Hilbert class fields -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open RayClass

local notation "I" => IdeleGroup K
local notation "C" => IdeleClassGroup K
local notation "V" => HeightOneSpectrum (𝓞 K)
local notation "A" => Classes K Set.univ
local notation "D₀" => Subgroup.connectedComponentOfOne A

open GlobalClassFieldTheory.GlobalClassFields GlobalClassFieldTheory.Reciprocity

theorem discrete_component_quotient : DiscreteTopology (A ⧸ D₀) := by
  have := discrete_narrowRay K 0
  exact (finiteRayEquiv K 0 _ (finiteRayUnits_zero K)).symm.toHomeomorph.discreteTopology

theorem component_le_archimedean : D₀ ≤ archimedean K := by
  rw [← toOrdinary_ker]
  intro a ha
  change narrowToClassGroup (narrowEquiv K (QuotientGroup.mk a)) = 1
  rw [(QuotientGroup.eq_one_iff a).mpr ha, map_one, map_one]

theorem discrete_archimedean_quotient : DiscreteTopology (A ⧸ archimedean K) :=
  QuotientGroup.discreteTopology (Subgroup.isOpen_mono (component_le_archimedean K)
    (QuotientGroup.discreteTopology_iff.mp (discrete_component_quotient K)))

/-- Keeping real signs gives the field unramified at all finite places. -/
def bigHilbertEquiv : (A ⧸ D₀) ≃ₜ* Gal(bigHilbertClassField K/K) := by
  have := discrete_component_quotient K
  exact { (narrowEquiv K).trans
      (arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal (K := K)).symm with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

@[simp]
theorem bigHilbertEquiv_mk (a : I) :
    bigHilbertEquiv K (QuotientGroup.mk (fromIdele K Set.univ a)) =
      arithmeticGlobalNormResidueMonoidHom K (bigHilbertClassField K)
        (IdeleGroup.toStandardClass K a) := by
  let e := arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal (K := K)
  change e.symm (narrowEquiv K _) = _
  rw [MulEquiv.symm_apply_eq, narrowEquiv_mk]
  exact (arithmeticBigHilbertClassFieldGaloisEquivNarrowClassGroupOverOriginal_idele a).symm

/-- Removing every archimedean factor gives the everywhere unramified
field, in which all real places split. -/
def smallHilbertEquiv :
    (A ⧸ archimedean K) ≃ₜ* Gal(smallHilbertClassField K/K) := by
  have := discrete_archimedean_quotient K
  exact { (ordinaryEquiv K).trans
      (arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal (K := K)).symm with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

@[simp]
theorem smallHilbertEquiv_mk (a : I) :
    smallHilbertEquiv K (QuotientGroup.mk (fromIdele K Set.univ a)) =
      arithmeticGlobalNormResidueMonoidHom K (smallHilbertClassField K)
        (IdeleGroup.toStandardClass K a) := by
  let e := arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal (K := K)
  change e.symm (ordinaryEquiv K _) = _
  rw [MulEquiv.symm_apply_eq, ordinaryEquiv_mk]
  exact (arithmeticSmallHilbertClassFieldGaloisEquivClassGroupOverOriginal_idele a).symm

/-- Forgetting the signs is the quotient map between the two presentations. -/
theorem narrowToClassGroup_compat (a : A) :
    narrowToClassGroup (narrowEquiv K (QuotientGroup.mk a)) =
      ordinaryEquiv K (QuotientGroup.mk a) := by
  obtain ⟨x, rfl⟩ := surjective_fromIdele K Set.univ a
  rw [narrowEquiv_mk, ordinaryEquiv_mk]
  exact narrowToClassGroup_mk x

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
