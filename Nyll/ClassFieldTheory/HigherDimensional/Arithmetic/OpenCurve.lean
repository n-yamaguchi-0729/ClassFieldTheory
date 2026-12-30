/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.PrimeLift
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.CycleMap
public import Nyll.EtaleFundamentalGroups.Purity.ConnectedCoverGenericNormalizationFinite

/-! # Arithmetic curve reciprocity on genuine closed points -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [IsIntegral X]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]

local notation "U" => places K (Set.range j)
local notation "D" => Subgroup.connectedComponentOfOne (Classes K U)
local notation "p" => genericSource K j

instance quasiCompact_genericSource : QuasiCompact (genericSource K j) := by
  have : QuasiCompact (genericSource K j ≫ j) := by
    rw [genericSource_comp]
    infer_instance
  exact QuasiCompact.of_comp _ j

variable {L : Type u} [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ X)

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)

/-- Reciprocity at any geometric base point, with the canonical generic source. -/
def curveReciprocity : Classes K U →ₜ* Π := by
  have := IsNormalIntegral.of_isOpenImmersion j
  exact schemeReciprocity K j p (genericSource_comp K j) z

/-- Bidirectional comparison between connected components of the arithmetic
curve class group and the abelianized fundamental group. -/
def curveEquiv : (Classes K U ⧸ D) ≃ₜ* Π := by
  have := IsNormalIntegral.of_isOpenImmersion j
  exact fundamentalEquiv K j p (genericSource_comp K j) z

@[simp]
theorem curveEquiv_mk (a : Classes K U) :
    curveEquiv K j z (QuotientGroup.mk a) = curveReciprocity K j z a := rfl

theorem curveReciprocity_surjective : Function.Surjective (curveReciprocity K j z) :=
  (curveEquiv K j z).surjective.comp (QuotientGroup.mk'_surjective D)

theorem curveReciprocity_ker : (curveReciprocity K j z).toMonoidHom.ker = D := by
  have := IsNormalIntegral.of_isOpenImmersion j
  exact schemeReciprocity_ker K j p (genericSource_comp K j) z

/-- The actual closed-point generator maps to the arithmetic Frobenius
of the residue field, without an inverse or a residue-degree factor. -/
theorem curveReciprocity_point (x : closedPoints X) :
    let := finite_residueField K j x
    curveReciprocity K j z (cycles K j (ZeroCycle.point x)).toMul = closedPointFrobenius z x := by
  intro fin
  obtain ⟨v, rfl⟩ := (primePoint_bijective K j).surjective x
  have := IsNormalIntegral.of_isOpenImmersion j
  rw [cycles_prime]
  exact (schemeReciprocity_prime K j p (genericSource_comp K j) v.val v.property
    (primeSource K j v) (primeSource_comp K j v) z).trans (primeSource_frobenius K j v z)

/-- The point formula uniquely characterizes the complete continuous map. -/
theorem curveReciprocity_unique (φ : Classes K U →ₜ* Π)
    (h : ∀ x : closedPoints X, let := finite_residueField K j x
      φ (cycles K j (ZeroCycle.point x)).toMul = closedPointFrobenius z x) :
    φ = curveReciprocity K j z := by
  have : T2Space (Additive Π) := inferInstanceAs (T2Space Π)
  have he : φ.toMonoidHom.toAdditive = (curveReciprocity K j z).toMonoidHom.toAdditive :=
    continuous_hom_ext K j φ.continuous (curveReciprocity K j z).continuous fun x =>
      congrArg Additive.ofMul ((h x).trans (curveReciprocity_point K j z x).symm)
  apply DFunLike.ext
  intro a
  exact congrArg (Additive.toMul : Additive Π → Π) (DFunLike.congr_fun he (Additive.ofMul a))

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
