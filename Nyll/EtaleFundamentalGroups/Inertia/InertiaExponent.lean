/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.RadicalInertia
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteNormalizationPrime
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteUniformizerRadical
import Nyll.EtaleFundamentalGroups.Inertia.OriginalFiniteNormalizationInertia
import Nyll.EtaleFundamentalGroups.Inertia.NativeFiniteNormalizationTameProperties
import Nyll.SchemeTheory.Normalization.IntegralClosureAutomorphisms

public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteNormalizationInertiaImage
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Roots killing representations defined just on inertia

The order of the global Galois group can be divisible by the residue
characteristic. Only the inertia representation needs the given exponent.
-/

public section

namespace EtaleFundamentalGroups.Inertia

open SchemeTheory

universe u v

attribute [local instance] normalizationInertiaImageAction

section Finite

variable {A K L : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]

/-- The finite normalization criterion for a representation of the inertia
subgroup of the field, with no extension of the representation required. -/
theorem finite_field_inertia_fixed_radical (Q : Ideal (integralClosure A L)) [Q.IsPrime]
    [Q.LiesOver (IsLocalRing.maximalIdeal A)] {π : A} (hπ : Irreducible π)
    {n : ℕ} (hn : IsUnit (n : A)) {β : L} (hβ : β ^ n = algebraMap A L π)
    {D : Type*} [Group D] (χ : Q.inertia Gal(L/K) →* D) (hχ : ∀ g, χ g ^ n = 1)
    (σ : Q.inertia Gal(L/K)) (hfix : σ.val β = β) : χ σ = 1 := by
  let B := integralClosure A L
  have hpos : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl
    exact hn.ne_zero Nat.cast_zero)
  obtain ⟨γ, hγ, hγ'⟩ := exists_integralClosure_radical_of_pow_eq A L n hpos π β hβ
  have : IsDedekindDomain B := integralClosure.isDedekindDomain A K L
  have : Module.IsTorsionFree A L := .trans_faithfulSMul A K L
  have : Module.IsTorsionFree A B :=
    inferInstanceAs (Module.IsTorsionFree A (integralClosure A L))
  have : Module.Finite A B :=
    nativeNormalization_finite A K (CommAlgCat.of A L) (Field.toIsField L)
  have := integralClosure_automorphisms_isGaloisGroup A K L
  have hQ := Ideal.ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field A) Q
  have : Q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hQ
  let e : Q.inertia Gal(L/K) ≃* Q.inertia (B ≃ₐ[A] B) :=
    originalFiniteNormalizationInertiaEquiv A K L Q
  have h : (e σ).val γ = γ := by
    apply Subtype.ext
    change σ.val γ.val = γ.val
    rw [hγ, hfix]
  let ψ := χ.comp e.symm.toMonoidHom
  have he : ψ (e σ) = 1 :=
    finite_inertia_eq_one_of_fixed_radical Q hQ hπ hn hγ' ψ (fun g => hχ _) (e σ) h
  change χ (e.symm (e σ)) = 1 at he
  rwa [e.symm_apply_apply] at he

end Finite

variable {A K L : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [IsGalois K L]

/-- A continuous discrete representation of absolute inertia killed by
`n` vanishes on the stabilizer of an `n`-th root of a uniformizer. -/
theorem absolute_inertia_fixed_radical (Q : Ideal (integralClosure A L)) [Q.IsMaximal]
    {π : A} (hπ : Irreducible π) {n : ℕ} (hn : IsUnit (n : A))
    {β : L} (hβ : β ^ n = algebraMap A L π)
    {D : Type v} [Group D] [TopologicalSpace D] [DiscreteTopology D]
    (χ : Q.inertia Gal(L/K) →ₜ* D) (hχ : ∀ g, χ g ^ n = 1)
    (σ : Q.inertia Gal(L/K)) (hfix : σ.val β = β) : χ σ = 1 := by
  have ho : IsOpen (χ ⁻¹' {1}) := (isOpen_discrete _).preimage χ.continuous
  obtain ⟨U, hu, he⟩ := isOpen_induced_iff.mp ho
  have h1 : (1 : Gal(L/K)) ∈ U :=
    show (1 : Q.inertia Gal(L/K)) ∈ Subtype.val ⁻¹' U by rw [he]; exact map_one χ
  have hu' := hu.inter (stabilizer_isOpen_of_isIntegral (K := K) β)
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal K L _).mp
    (hu'.mem_nhds ⟨h1, Subgroup.one_mem _⟩)
  have hb : β ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
    exact fun _ hτ => (hE hτ).2
  let γ : E := ⟨β, hb⟩
  have : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable (F := K) E L
  have : IsGalois K E := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A E L := IsScalarTower.of_algebraMap_eq fun x =>
    (IsScalarTower.algebraMap_apply A K L x).trans
      ((IsScalarTower.algebraMap_apply K E L (algebraMap A K x)))
  have hγ : γ ^ n = algebraMap A E π := by
    apply (algebraMap E L).injective
    rw [map_pow, ← IsScalarTower.algebraMap_apply]
    exact hβ
  have : Q.LiesOver (IsLocalRing.maximalIdeal A) :=
    ⟨(IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q)).symm⟩
  let P := absoluteNormalizationPrimeContraction (L := E) Q
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) E
  have him : (Q.inertia Gal(L/K)).map r = P.inertia Gal(E/K) :=
    absoluteNormalizationPrime_inertia_map_eq_contraction Q
  let f : Q.inertia Gal(L/K) →* P.inertia Gal(E/K) :=
    (r.comp (Q.inertia Gal(L/K)).subtype).codRestrict _ fun g =>
      him.le (Subgroup.mem_map_of_mem _ g.property)
  have hs : Function.Surjective f := by
    intro g
    obtain ⟨τ, hτ, heq⟩ := him.ge g.property
    exact ⟨⟨τ, hτ⟩, Subtype.ext heq⟩
  have hk : f.ker ≤ χ.toMonoidHom.ker := by
    intro g hg
    have hr : g.val ∈ r.ker := congrArg Subtype.val (show f g = 1 from hg)
    unfold r at hr
    rw [E.restrictNormalHom_ker] at hr
    change g ∈ χ ⁻¹' ({1} : Set D)
    rw [← he]
    exact (hE hr).1
  let ψ := f.liftOfSurjective hs ⟨χ.toMonoidHom, hk⟩
  have hp (g) : ψ (f g) = χ g := f.liftOfRightInverse_comp_apply _ _ _ g
  have hm (g) : ψ g ^ n = 1 := by
    obtain ⟨g, rfl⟩ := hs g
    rw [hp, hχ]
  rw [← hp]
  apply finite_field_inertia_fixed_radical P hπ hn hγ ψ hm
  exact Subtype.ext ((AlgEquiv.restrictNormal_apply E σ.val γ).trans hfix)

end EtaleFundamentalGroups.Inertia
