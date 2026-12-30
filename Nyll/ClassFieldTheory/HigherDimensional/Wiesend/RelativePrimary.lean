/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeVertical
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.PrimeToCharacteristic
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.PrimaryCorrespondence

/-! # Extension of primary characters on the relative tame quotient -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral


open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X R : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))
    [Smooth p] [IsSeparated p] [QuasiCompact p] (g : X ⟶ R) (z : Spec (.of Ω) ⟶ X)

section Extension

variable {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (φ : RelativeClasses p g →+ T)

/-- Descend a character through the closed subgroup of relative wild inertia.
Uniqueness is for all continuous extensions of the specified character. -/
theorem relative_extension_of_interpolates (hc : Continuous φ)
    (h : Interpolates p (φ.comp (relativeQuotient p g)) (𝟙 X)) :
    ∃! ψ : Additive (RelativeAbelian p g z) →+ T,
      Continuous ψ ∧ ψ.comp (relativeReciprocity p g z) = φ := by
  obtain ⟨ψ, ⟨hψ, he⟩, _⟩ := h.extension (hc.comp (continuous_relativeQuotient p g)) z
  have hk : relativeMonodromy p g z ≤ ψ.ker := by
    rw [relativeMonodromy_eq]
    apply AddSubgroup.topologicalClosure_minimal
    · rintro _ ⟨a, ha, rfl⟩
      change ψ.comp (reciprocity p z) a = 0
      rw [he, AddMonoidHom.comp_apply,
        show relativeQuotient p g a = 0 from (QuotientAddGroup.eq_zero_iff _).mpr ha, map_zero]
    · exact isClosed_singleton.preimage hψ
  let v := QuotientGroup.lift (AddSubgroup.toSubgroup' (relativeMonodromy p g z))
    ψ.toMultiplicativeRight (fun _ ha => hk ha)
  have hv : Continuous v := continuous_coinduced_dom.2 hψ
  refine ⟨v.toAdditiveLeft, ⟨hv, ?_⟩, ?_⟩
  · apply AddMonoidHom.ext
    intro b
    obtain ⟨a, rfl⟩ := surjective_relativeQuotient p g b
    exact DFunLike.congr_fun he a
  · rintro χ ⟨hc', hχ⟩
    apply DFunLike.coe_injective
    apply (dense_relativeReciprocity p g z).equalizer hc' hv
    funext b
    obtain ⟨a, rfl⟩ := surjective_relativeQuotient p g b
    exact (DFunLike.congr_fun hχ _).trans (DFunLike.congr_fun he a).symm

end Extension

variable (h : RelativeCriterion p z g (toRelative p g z) (𝟙 X))

include h in
theorem hasOpenRelativeCurve :
    HasOpenRelativeCurve p z g (toRelative p g z) := by
  apply h.curve z
  rw [abelianFundamentalGroupHom_id]
  change IsOpen (Set.range (toRelative p g z))
  rw [(surjective_toRelative p g z).range_eq]
  exact isOpen_univ

local notation "T" => AddCircle (1 : ℚ)

include h in
/-- Only the characteristic-primary part needs the relative test.
At other primes the character is already tame at every point. -/
theorem relative_primary_extension (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d]
    (hg : g ≫ d = p) (ℓ : ℕ) (hℓ : ℓ.Prime) (φ : RelativeClasses p g →+ T)
    (hp : IsPrimaryCharacter ℓ φ) (hc : @Continuous (RelativeClasses p g) T _ ⊥ φ) :
    ∃ ψ : Additive (RelativeAbelian p g z) →+ T,
      @Continuous (Additive (RelativeAbelian p g z)) T _ ⊥ ψ ∧
        ψ.comp (relativeReciprocity p g z) = φ := by
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  apply ExistsUnique.exists
  apply relative_extension_of_interpolates p g z φ hc
  let θ := φ.comp (relativeQuotient p g)
  have hθ : Continuous θ := hc.comp (continuous_relativeQuotient p g)
  have hv : IsPrimaryCharacter ℓ θ := fun a => hp (relativeQuotient p g a)
  by_cases he : ℓ = ringChar k
  · subst ℓ
    apply h.primary θ hv hθ
    refine verticalUnits_of_relative p g d hg θ hθ ?_ hv
    intro a ha
    change φ (relativeQuotient p g a) = 0
    rw [show relativeQuotient p g a = 0 from (QuotientAddGroup.eq_zero_iff _).mpr ha, map_zero]
  exact interpolates_of_tame_primary p isAddTorsion_rationalCircle θ hθ
    (wildSubgroup_le_of_primary p hℓ he θ hθ hv) hℓ hv

end HigherDimensionalClassFieldTheory.Wiesend
