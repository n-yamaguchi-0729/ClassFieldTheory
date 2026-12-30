/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.InvariantResidue
public import Nyll.EtaleFundamentalGroups.Inertia.PrimeInertiaRoot
import Nyll.EtaleFundamentalGroups.Inertia.FiniteIdealCanonicalTameConjugation
import Nyll.EtaleFundamentalGroups.Inertia.FiniteIdealTameExactness
import Nyll.EtaleFundamentalGroups.Inertia.NormalizationResidueCharacteristic
import Nyll.EtaleFundamentalGroups.Inertia.OriginalFiniteNormalizationInertia
import Nyll.EtaleFundamentalGroups.Inertia.NativeFiniteNormalizationTameProperties
import Nyll.SchemeTheory.Normalization.IntegralClosureAutomorphisms

/-! # Orders of abelian inertia in residue characteristic zero -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing SchemeTheory
open scoped Pointwise
open RamificationTheory.HilbertRamification.DiscreteValuationRing

namespace EtaleFundamentalGroups.Inertia

section Ideal

variable {A B : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.Finite A B] [Module.IsTorsionFree A B] [IsGaloisGroup (B ≃ₐ[A] B) A B]
    (Q : Ideal B) [Q.IsMaximal] [Q.LiesOver (maximalIdeal A)] (hQ : Q ≠ ⊥)

include hQ in
/-- The order of the entire inertia group occurs as a primitive root
in the base residue field. Conjugation equivariance forces every tame
character value to be invariant under the decomposition group. -/
theorem exists_primitiveRoot_of_abelian_inertia [CharZero (ResidueField A)]
    (hc : ∀ σ τ : B ≃ₐ[A] B, σ * τ = τ * σ) :
    ∃ x : ResidueField A, IsPrimitiveRoot x (Nat.card (Q.inertia (B ≃ₐ[A] B))) := by
  let G := B ≃ₐ[A] B
  let n := finiteIdealTameOrder B G Q hQ
  have hn : Nat.card (Q.inertia G) = n := by
    obtain ⟨m, hm⟩ := finiteIdealWildOrder_exists_expChar_pow A B Q hQ
    rw [finiteIdealInertia_card_eq_tame_mul_wild B G Q hQ, hm,
      idealResidue_ringExpChar_eq_baseResidue A B Q, ringExpChar, ringChar.eq _ 0,
      max_eq_right (Nat.zero_le _), one_pow, mul_one]
  rw [hn]
  have : NeZero n := ⟨hn ▸ Nat.card_pos.ne'⟩
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hQ
    (Localization.AtPrime Q)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Q.ResidueField, IsPrimitiveRoot ζ n :=
    exists_primitiveRoot_tameOrder (Localization.AtPrime Q) (MulAction.stabilizer G Q)
  obtain ⟨σ, hσ⟩ := finiteIdealTameCharacterGroupMap_surjective B G Q hQ hζ.toRootsOfUnity
  have hfix (d : MulAction.stabilizer G Q) : d • ζ = ζ := by
    have hconj : nativeIdealInertiaConjugate B G Q d σ = σ := by
      apply Subtype.ext
      change d.val * σ.val * d.val⁻¹ = σ.val
      rw [hc, inv_mul_cancel_left]
    have h := finiteIdealTameCharacterGroupMap_pow_conjugate B G Q hQ 1 d σ
    rw [hconj, pow_one, hσ] at h
    exact congrArg (fun u : rootsOfUnity n Q.ResidueField ↦ (u.val : Q.ResidueField)) h.symm
  obtain ⟨f, x, rfl⟩ := exists_residue_lift_of_fixed (A := A) (G := G) Q ζ hfix
  exact ⟨x, hζ.of_map_of_injective f.injective⟩

end Ideal

attribute [local instance] normalizationInertiaImageAction

/-- Apply the order bound to the actual Galois group of a finite
abelian extension of the fraction field of a DVR. -/
theorem exists_primitiveRoot_of_abelian_galois_inertia {A K L : Type u} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]
    [CharZero (ResidueField A)]
    (Q : Ideal (integralClosure A L)) [Q.IsPrime] [Q.LiesOver (maximalIdeal A)]
    (hc : ∀ σ τ : Gal(L/K), σ * τ = τ * σ) :
    ∃ x : ResidueField A, IsPrimitiveRoot x (Nat.card (Q.inertia Gal(L/K))) := by
  let B := integralClosure A L
  have : IsDedekindDomain B := integralClosure.isDedekindDomain A K L
  have : Module.IsTorsionFree A L := .trans_faithfulSMul A K L
  have : Module.IsTorsionFree A B :=
    inferInstanceAs (Module.IsTorsionFree A (integralClosure A L))
  have : Module.Finite A B :=
    nativeNormalization_finite A K (CommAlgCat.of A L) (Field.toIsField L)
  have := integralClosure_automorphisms_isGaloisGroup A K L
  have hQ := Ideal.ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field A) Q
  have : Q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hQ
  have : IsFractionRing B L :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K L (integralClosure A L)
  let e : Q.inertia Gal(L/K) ≃* Q.inertia (B ≃ₐ[A] B) :=
    originalFiniteNormalizationInertiaEquiv A K L Q
  rw [Nat.card_congr e.toEquiv]
  apply exists_primitiveRoot_of_abelian_inertia Q hQ
  intro σ τ
  apply (galRestrict A K L B).symm.injective
  rw [map_mul, map_mul, hc]

end EtaleFundamentalGroups.Inertia
