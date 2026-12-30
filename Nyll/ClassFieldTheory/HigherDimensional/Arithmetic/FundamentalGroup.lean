/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.GenericKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianBasePoint
public import Nyll.ProCGroups.Order.ProcyclicQuotients

/-! # Arithmetic reciprocity for an open of a number ring -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian EtaleFundamentalGroups

variable {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (p : Spec (.of K) ⟶ X) [IsDominant p] [IsPreimmersion p] [QuasiCompact p]
    (hp : p ≫ j = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))

local notation "Ω" => SeparableClosure K
local notation "η" => (ξ K Ω ≫ p)
local notation "U" => places K (Set.range j)
local notation "G" => TopologicalAbelianization Gal(Ω/K)
local notation "π" => TopologicalAbelianization π₁ᵉᵗ(η)
local notation "ρ" => TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom K Ω p)
local notation "D" => Subgroup.connectedComponentOfOne (Classes K U)

/-- The quotient in global class field theory is the étale fundamental
group abelianized, at the supplied geometric generic point. -/
def genericEquiv : ArtinQuotient K U ≃ₜ* π :=
  ProCGroups.ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective ρ
    (TopologicalAbelianization.surjective_map_of_surjective _
      (fieldSourceAbsoluteGaloisHom_surjective K Ω p)) (genericKernel K j p hp)

@[simp]
theorem genericEquiv_mk (g : G) : genericEquiv K j p hp (QuotientGroup.mk g) = ρ g :=
  ProCGroups.ContinuousMonoidHom.quotientContinuousMulEquivOfSurjective_mk ρ
    (TopologicalAbelianization.surjective_map_of_surjective _
      (fieldSourceAbsoluteGaloisHom_surjective K Ω p)) (genericKernel K j p hp) g

variable {L : Type u} [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ X)

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)

/-- Isomorphism on components for the full arithmetic curve group,
at an arbitrary geometric point. -/
def fundamentalEquiv : (Classes K U ⧸ D) ≃ₜ* Π :=
  ((componentEquiv K U).trans (genericEquiv K j p hp)).trans (abelianBasePoint η z)

/-- Continuous arithmetic reciprocity in the fundamental group itself. -/
def schemeReciprocity : Classes K U →ₜ* Π :=
  (ContinuousMonoidHom.ofClass ((genericEquiv K j p hp).trans (abelianBasePoint η z))).comp
    (reciprocity K U)

@[simp]
theorem fundamentalEquiv_mk (a : Classes K U) :
    fundamentalEquiv K j p hp z (QuotientGroup.mk a) = schemeReciprocity K j p hp z a := rfl

theorem schemeReciprocity_fromIdeleClass (a : IdeleClassGroup K) :
    schemeReciprocity K j p hp z (fromIdeleClass K U a) =
      abelianBasePoint η z (ρ (absoluteArtin K a)) :=
  congrArg (abelianBasePoint η z) (genericEquiv_mk K j p hp (absoluteArtin K a))

/-- The inverse comparison can be computed with any idèle class whose
Artin symbol represents the given automorphism. -/
theorem fundamentalEquiv_symm_artin (a : IdeleClassGroup K) :
    (fundamentalEquiv K j p hp z).symm (abelianBasePoint η z (ρ (absoluteArtin K a))) =
      QuotientGroup.mk (fromIdeleClass K U a) := by
  rw [← schemeReciprocity_fromIdeleClass K j p hp z a, ← fundamentalEquiv_mk]
  exact ContinuousMulEquiv.symm_apply_apply _ _

theorem schemeReciprocity_surjective : Function.Surjective (schemeReciprocity K j p hp z) :=
  (fundamentalEquiv K j p hp z).surjective.comp (QuotientGroup.mk'_surjective D)

theorem schemeReciprocity_ker : (schemeReciprocity K j p hp z).toMonoidHom.ker = D := by
  ext a
  rw [MonoidHom.mem_ker]
  change fundamentalEquiv K j p hp z (QuotientGroup.mk a) = 1 ↔ a ∈ D
  rw [map_eq_one_iff _ (fundamentalEquiv K j p hp z).injective]
  exact QuotientGroup.eq_one_iff a

theorem isQuotientMap_schemeReciprocity : IsQuotientMap (schemeReciprocity K j p hp z) :=
  (fundamentalEquiv K j p hp z).toHomeomorph.isQuotientMap.comp
    (QuotientGroup.isQuotientMap_mk D)

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
