/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.IntegerPlaces
public import Nyll.EtaleFundamentalGroups.Normalization.OpenSubfield
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Generic and residue points on an open of a number ring -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped nonZeroDivisors
attribute [local instance] Ideal.Quotient.field

variable {X : Scheme.{u}} [IsIntegral X]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]

local notation "U" => places K (Set.range j)
local notation "a" => Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))

/-- The fraction-field point is dense in the spectrum of the integers. -/
theorem dominant_fraction : IsDominant a := by
  rw [isDominant_iff]
  change DenseRange (PrimeSpectrum.comap (algebraMap (𝓞 K) K))
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective (𝓞 K) K)]
  exact bot_le

theorem range_generic_subset : Set.range a ⊆ Set.range j := by
  have hd := dominant_fraction K
  obtain ⟨x, hx⟩ := (a).denseRange.exists_mem_open j.isOpenEmbedding.isOpen_range
    (Set.range_nonempty j)
  rintro _ ⟨y, rfl⟩
  rwa [Subsingleton.elim y x]

/-- The generic source with the original number field as coefficient field. -/
def genericSource : Spec (.of K) ⟶ X :=
  IsOpenImmersion.lift j a (range_generic_subset K j)

@[reassoc (attr := simp)]
theorem genericSource_comp : genericSource K j ≫ j = a :=
  IsOpenImmersion.lift_fac _ _ _

instance : IsPreimmersion (genericSource K j) := by
  have : IsPreimmersion (genericSource K j ≫ j) := by
    rw [genericSource_comp]
    exact IsPreimmersion.of_isLocalization (𝓞 K)⁰
  exact IsPreimmersion.of_comp _ j

instance : IsDominant (genericSource K j) := by
  have : IsDominant (genericSource K j ≫ j) := by
    rw [genericSource_comp]
    exact dominant_fraction K
  exact IsDominant.of_comp_of_isOpenImmersion _ j

/-- Compactification adds only finitely many nonarchimedean places. -/
theorem finite_missing_places : (Uᶜ).Finite := by
  let x := Classical.arbitrary X
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hr, hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show j x ∈ Set.range j from ⟨x, rfl⟩) j.isOpenEmbedding.isOpen_range
  have h0 : r ≠ (0 : 𝓞 K) := by
    intro he
    exact hr (he.symm ▸ (j x).asIdeal.zero_mem)
  have hh : Ideal.span {r} ≠ (0 : Ideal (𝓞 K)) := by
    rwa [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
  refine (Ideal.finite_factors hh).subset fun v hv => ?_
  change v.asIdeal ∣ Ideal.span {r}
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact not_not.mp (fun h => hv (hsub (show (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 K)) ∈
    PrimeSpectrum.basicOpen r from h)))

omit [IsIntegral X]

variable (v : places K (Set.range j))

local notation "κ" => (𝓞 K ⧸ v.val.asIdeal)
local notation "q" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk v.val.asIdeal))

omit [IsIntegral X] [IsOpenImmersion j] in
theorem quotient_apply (x : Spec (.of κ)) :
    q x = (⟨v.val.asIdeal, v.val.isPrime⟩ : PrimeSpectrum (𝓞 K)) := by
  rw [Subsingleton.elim x (⟨⊥, inferInstance⟩ : PrimeSpectrum κ)]
  apply PrimeSpectrum.ext
  ext r
  exact Ideal.Quotient.eq_zero_iff_mem

/-- The prime as a point defined over its own quotient field. -/
def primeSource : Spec (.of κ) ⟶ X :=
  IsOpenImmersion.lift j q (by
    rintro _ ⟨x, rfl⟩
    rw [quotient_apply K j v x]
    exact v.property)

@[reassoc (attr := simp)]
theorem primeSource_comp : primeSource K j v ≫ j = q :=
  IsOpenImmersion.lift_fac _ _ _

instance : IsPreimmersion (primeSource K j v) := by
  have : IsPreimmersion (primeSource K j v ≫ j) := by
    rw [primeSource_comp]
    have : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective _
      Ideal.Quotient.mk_surjective
    infer_instance
  exact IsPreimmersion.of_comp _ j

theorem primeSource_image (x : Spec (.of κ)) :
    j (primeSource K j v x) = (⟨v.val.asIdeal, v.val.isPrime⟩ : PrimeSpectrum (𝓞 K)) := by
  rw [← Scheme.Hom.comp_apply, primeSource_comp, quotient_apply]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
