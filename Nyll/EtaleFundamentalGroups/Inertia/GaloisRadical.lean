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

/-! # Bounded Galois characters at a root of a uniformizer -/

public section

namespace EtaleFundamentalGroups.Inertia

open SchemeTheory

universe u

attribute [local instance] normalizationInertiaImageAction

variable {A K L : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]

/-- Pass from automorphisms of the normalization to the field inertia
at the same prime, with the specified root in the extension field. -/
theorem finite_galois_eq_one_of_fixed_radical (Q : Ideal (integralClosure A L)) [Q.IsPrime]
    [Q.LiesOver (IsLocalRing.maximalIdeal A)] {π : A} (hπ : Irreducible π)
    {n : ℕ} (hn : IsUnit (n : A)) {β : L} (hβ : β ^ n = algebraMap A L π)
    {D : Type*} [Group D] (χ : Gal(L/K) →* D) (hχ : ∀ g, χ g ^ n = 1)
    (σ : Gal(L/K)) (hσ : σ ∈ Q.inertia Gal(L/K)) (hfix : σ β = β) : χ σ = 1 := by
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
  let τ : Q.inertia Gal(L/K) := ⟨σ, hσ⟩
  have h : (e τ).val γ = γ := by
    apply Subtype.ext
    change σ γ.val = γ.val
    rw [hγ, hfix]
  let ψ := χ.comp ((Q.inertia Gal(L/K)).subtype.comp e.symm.toMonoidHom)
  have he : ψ (e τ) = 1 :=
    finite_inertia_eq_one_of_fixed_radical Q hQ hπ hn hγ' ψ (fun g => hχ _) (e τ) h
  change χ (e.symm (e τ)).val = 1 at he
  rwa [e.symm_apply_apply] at he

end EtaleFundamentalGroups.Inertia
