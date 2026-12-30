/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.GaloisRadical
import Nyll.EtaleFundamentalGroups.Inertia.OriginalFiniteNormalizationInertia
import Nyll.EtaleFundamentalGroups.Inertia.NativeFiniteNormalizationTameProperties
import Nyll.SchemeTheory.Normalization.IntegralClosureAutomorphisms

/-! # Roots of unity forced by inertia of prime order -/

public section

open IsLocalRing SchemeTheory
open scoped Pointwise
open RamificationTheory.HilbertRamification.DiscreteValuationRing

universe u

namespace EtaleFundamentalGroups.Inertia

section Residue

variable (A B G : Type u) [CommRing A] [IsLocalRing A] [CommRing B]
    [Algebra A B] [Group G] [MulSemiringAction G B] [Algebra.IsInvariant A B G]

/-- When the entire finite group is inertia and its order is a unit,
the averaging operator lifts every residue class to the base ring. -/
theorem residue_surjective_of_full_inertia [Finite G]
    (Q : Ideal B) [Q.IsMaximal] [Q.LiesOver (maximalIdeal A)]
    (hi : Q.inertia G = ⊤) (hn : IsUnit (Nat.card G : A)) :
    ∃ f : ResidueField A →+* Q.ResidueField, Function.Surjective f := by
  classical
  let := Fintype.ofFinite G
  let φ := algebraMap B Q.ResidueField
  let f : ResidueField A →+* Q.ResidueField :=
    Ideal.Quotient.lift (maximalIdeal A) (φ.comp (algebraMap A B)) (by
    intro a ha
    rw [Q.over_def (maximalIdeal A)] at ha
    exact Ideal.algebraMap_residueField_eq_zero.mpr ha)
  refine ⟨f, fun x => ?_⟩
  obtain ⟨b, hb⟩ := Q.algebraMap_residueField_surjective x
  have hf (g : G) : φ (g • b) = x := by
    rw [← hb]
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.algebraMap_residueField_eq_zero.mpr
      (Ideal.mem_inertia.mp (show g ∈ Q.inertia G by rw [hi]; trivial) b)
  have hs (g : G) : g • ∑ τ : G, τ • b = ∑ τ : G, τ • b := by
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun τ => (mul_smul g τ b).symm
  obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) _ hs
  have he : f (residue A a) = Nat.card G • x := by
    change φ (algebraMap A B a) = _
    rw [ha, map_sum, Nat.card_eq_fintype_card]
    simp only [hf, Finset.sum_const, Finset.card_univ]
  have hu : IsUnit (Nat.card G : ResidueField A) := by
    simpa only [map_natCast] using hn.map (residue A)
  refine ⟨↑(hu.unit⁻¹) * residue A a, ?_⟩
  rw [map_mul, he, nsmul_eq_mul, ← mul_assoc, ← map_natCast f, ← map_mul,
    show (↑(hu.unit⁻¹) : ResidueField A) * (Nat.card G : ResidueField A) = 1 from
      hu.unit.inv_val, map_one, one_mul]

end Residue

section Normalization

variable {A B : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.Finite A B] [Module.IsTorsionFree A B] [IsGaloisGroup (B ≃ₐ[A] B) A B]
    (Q : Ideal B) [Q.IsMaximal] [Q.LiesOver (maximalIdeal A)] (hQ : Q ≠ ⊥)

include hQ in
/-- A ramified cyclic extension of prime degree invertible at a DVR
forces a primitive root in the residue field of the original DVR. -/
theorem exists_primitiveRoot_of_prime_inertia {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hn : IsUnit (ℓ : A)) (hc : Nat.card (B ≃ₐ[A] B) = ℓ)
    (hi : Q.inertia (B ≃ₐ[A] B) ≠ ⊥) : ∃ x : ResidueField A, IsPrimitiveRoot x ℓ := by
  let G := B ≃ₐ[A] B
  have : Fact (Nat.card G).Prime := ⟨hc.symm ▸ hℓ⟩
  have he := (Q.inertia G).eq_bot_or_eq_top_of_prime_card.resolve_left hi
  obtain ⟨f, hf⟩ := residue_surjective_of_full_inertia A B G Q he (by rwa [hc])
  have ht : finiteIdealTameOrder B G Q hQ = ℓ := by
    have hm := finiteIdealInertia_card_eq_tame_mul_wild B G Q hQ
    obtain ⟨r, hr⟩ := finiteIdealWildOrder_exists_expChar_pow A B Q hQ
    rw [he, Subgroup.card_top, hc, hr] at hm
    have hu : IsUnit (ℓ : Q.ResidueField) := by
      simpa only [map_natCast] using
        hn.map ((algebraMap B Q.ResidueField).comp (algebraMap A B))
    have hcop : ℓ.Coprime (ringExpChar Q.ResidueField) := by
      rcases CharP.char_is_prime_or_zero Q.ResidueField (ringChar Q.ResidueField) with hp | hp
      · rw [ringExpChar, max_eq_left hp.one_le]
        exact (hp.coprime_iff_not_dvd.mpr ((CharP.isUnit_natCast_iff hp).mp hu)).symm
      · rw [ringExpChar, hp]
        exact Nat.coprime_one_right _
    have hd := (hcop.pow_right r).dvd_of_dvd_mul_right (dvd_of_eq hm)
    exact Nat.dvd_antisymm (hm ▸ dvd_mul_right _ _) hd
  have hζ : ∃ ζ : Q.ResidueField, IsPrimitiveRoot ζ (finiteIdealTameOrder B G Q hQ) := by
    let : IsDiscreteValuationRing (Localization.AtPrime Q) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hQ _
    exact exists_primitiveRoot_tameOrder (Localization.AtPrime Q) (MulAction.stabilizer G Q)
  rw [ht] at hζ
  obtain ⟨ζ, hζ⟩ := hζ
  obtain ⟨x, rfl⟩ := hf ζ
  exact ⟨x, hζ.of_map_of_injective f.injective⟩

end Normalization

attribute [local instance] normalizationInertiaImageAction

/-- At a DVR whose residue field does not contain a primitive root
of the indicated invertible prime order, a Galois group of order
dividing that prime has trivial inertia. -/
theorem prime_galois_inertia_eq_one {A K L : Type u} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]
    (Q : Ideal (integralClosure A L)) [Q.IsPrime] [Q.LiesOver (maximalIdeal A)]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hn : IsUnit (ℓ : A)) (hc : Nat.card Gal(L/K) ∣ ℓ)
    (hr : ¬ ∃ x : ResidueField A, IsPrimitiveRoot x ℓ)
    (σ : Gal(L/K)) (hσ : σ ∈ Q.inertia Gal(L/K)) : σ = 1 := by
  rcases (Nat.dvd_prime hℓ).mp hc with h | h
  · have : Subsingleton Gal(L/K) := Nat.card_eq_one_iff_unique.mp h |>.1
    exact Subsingleton.elim _ _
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
  have hc' : Nat.card (B ≃ₐ[A] B) = ℓ :=
    (Nat.card_congr (galRestrict A K L B).toEquiv).symm.trans h
  have hbot : Q.inertia (B ≃ₐ[A] B) = ⊥ := by
    by_contra hne
    exact hr (exists_primitiveRoot_of_prime_inertia Q hQ hℓ hn hc' hne)
  let e : Q.inertia Gal(L/K) ≃* Q.inertia (B ≃ₐ[A] B) :=
    originalFiniteNormalizationInertiaEquiv A K L Q
  let τ : Q.inertia Gal(L/K) := ⟨σ, hσ⟩
  have he : e τ = 1 := Subtype.ext (show (e τ).val ∈ (⊥ : Subgroup (B ≃ₐ[A] B)) from
    hbot ▸ (e τ).property)
  exact congrArg Subtype.val (e.injective (he.trans e.map_one.symm))

end EtaleFundamentalGroups.Inertia
