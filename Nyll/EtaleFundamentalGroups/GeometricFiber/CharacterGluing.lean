/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CharacterDescent
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.SchemeTheory.FiniteEtale.TwoOpenGluing
public import Nyll.ProCGroups.Abelian.FiniteQuotientDescent

/-! # Gluing discrete representations on two opens -/

public section

universe u

open CategoryTheory ProCGroups.Abelian

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} (U V : X.Opens)

local notation "i₁" => X.homOfLE (inf_le_left : U ⊓ V ≤ U)
local notation "i₂" => X.homOfLE (inf_le_right : U ⊓ V ≤ V)

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

/-- Descent of a cover of the intersection can be tested on the two
opens when every cover of their union extends to the ambient scheme. -/
theorem pullback_inf_essImage_of_essSurj_sup
    (hp : (pullback (U ⊔ V).ι).EssSurj) (W : FiniteEtale (U ⊓ V).toScheme)
    (hU : (pullback i₁).essImage W) (hV : (pullback i₂).essImage W) :
    (pullback (U ⊓ V).ι).essImage W := by
  obtain ⟨B, ⟨e⟩⟩ := hU
  obtain ⟨C, ⟨d⟩⟩ := hV
  obtain ⟨Z, ⟨eZ⟩, _⟩ := exists_glued_over_sup X U V B C (e ≪≫ d.symm)
  obtain ⟨D, ⟨eD⟩⟩ := hp.mem_essImage Z
  let j := X.homOfLE (le_sup_left : U ≤ U ⊔ V)
  let a : pullback U.ι ≅ pullback (U ⊔ V).ι ⋙ pullback j :=
    MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤)
      j (U ⊔ V).ι U.ι (X.homOfLE_ι _).symm
  let b : pullback (U ⊓ V).ι ≅ pullback U.ι ⋙ pullback i₁ :=
    MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤)
      i₁ U.ι (U ⊓ V).ι (X.homOfLE_ι _).symm
  exact ⟨D, ⟨b.app D ≪≫ (pullback i₁).mapIso
    (a.app D ≪≫ (pullback j).mapIso eD ≪≫ eZ) ≪≫ e⟩⟩

variable [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {A : Type*} [Group A] [TopologicalSpace A]

private theorem restriction_eq_of_agreement
    {R : X.Opens} (h : R ≤ U) (z : Spec (.of Ω) ⟶ R.toScheme)
    (χ : π₁ᵉᵗ(z ≫ R.ι) →ₜ* A) (ψ : π₁ᵉᵗ(z ≫ X.homOfLE h) →ₜ* A)
    (he : χ.comp (fundamentalGroupHom R.ι z) =
      ψ.comp (fundamentalGroupHom (X.homOfLE h) z)) :
    χ.comp (pointedFundamentalGroupHom U.ι (z ≫ X.homOfLE h) (z ≫ R.ι)
      (by rw [Category.assoc, Scheme.homOfLE_ι])) = ψ := by
  let j := X.homOfLE h
  have : Nonempty R := ⟨z (IsLocalRing.closedPoint Ω)⟩
  have : Nonempty U := ⟨(z ≫ j) (IsLocalRing.closedPoint Ω)⟩
  have hp : (z ≫ j) ≫ U.ι = z ≫ R.ι := by rw [Category.assoc, Scheme.homOfLE_ι]
  apply ContinuousMonoidHom.ext
  intro a
  obtain ⟨b, rfl⟩ := fundamentalGroupHom_surjective_of_isOpenImmersion j z a
  have hcomp : pointedFundamentalGroupHom U.ι (z ≫ j) (z ≫ R.ι) hp
      (fundamentalGroupHom j z b) = fundamentalGroupHom R.ι z b :=
    (pointedFundamentalGroupHom_apply U.ι (z ≫ j) (z ≫ R.ι) hp _).trans
      (fundamentalGroupHom_comp_of_eq j U.ι R.ι (X.homOfLE_ι h).symm z _ b)
  exact (congrArg χ hcomp).trans (DFunLike.congr_fun he b)

/-- Two discrete representations agreeing on the intersection extend
together whenever all finite étale covers of the union extend.
All comparisons use the given geometric point of the intersection. -/
theorem exists_character_extension_of_essSurj_sup [DiscreteTopology A]
    (hp : (pullback (U ⊔ V).ι).EssSurj) (z : Spec (.of Ω) ⟶ (U ⊓ V).toScheme)
    (χ₁ : π₁ᵉᵗ(z ≫ i₁) →ₜ* A) (χ₂ : π₁ᵉᵗ(z ≫ i₂) →ₜ* A)
    (he : χ₁.comp (fundamentalGroupHom i₁ z) = χ₂.comp (fundamentalGroupHom i₂ z)) :
    ∃ χ : π₁ᵉᵗ(z ≫ (U ⊓ V).ι) →ₜ* A,
      χ.comp (pointedFundamentalGroupHom U.ι (z ≫ i₁) (z ≫ (U ⊓ V).ι)
        (by rw [Category.assoc, Scheme.homOfLE_ι])) = χ₁ ∧
      χ.comp (pointedFundamentalGroupHom V.ι (z ≫ i₂) (z ≫ (U ⊓ V).ι)
        (by rw [Category.assoc, Scheme.homOfLE_ι])) = χ₂ := by
  have : Nonempty (U ⊓ V : X.Opens) := ⟨z (IsLocalRing.closedPoint Ω)⟩
  have : Nonempty U := ⟨(z ≫ i₁) (IsLocalRing.closedPoint Ω)⟩
  have : Nonempty V := ⟨(z ≫ i₂) (IsLocalRing.closedPoint Ω)⟩
  let τ := χ₁.comp (fundamentalGroupHom i₁ z)
  obtain ⟨W, _, hW⟩ := exists_cover_detecting_character_descent z τ
  have hU : (pullback i₁).essImage W := by
    apply (hW i₁ (fundamentalGroupHom_surjective_of_isOpenImmersion i₁ z)).mpr
    intro a ha
    exact (congrArg χ₁ (show fundamentalGroupHom i₁ z a = 1 from ha)).trans (map_one χ₁)
  have hV : (pullback i₂).essImage W := by
    apply (hW i₂ (fundamentalGroupHom_surjective_of_isOpenImmersion i₂ z)).mpr
    intro a ha
    exact (DFunLike.congr_fun he a).trans
      ((congrArg χ₂ (show fundamentalGroupHom i₂ z a = 1 from ha)).trans (map_one χ₂))
  have hs := fundamentalGroupHom_surjective_of_isOpenImmersion (U ⊓ V).ι z
  have hk := (hW _ hs).mp (pullback_inf_essImage_of_essSurj_sup U V hp W hU hV)
  obtain ⟨χ, hχ, _⟩ := existsUnique_continuous_factor_of_ker_le _ hs τ hk
  exact ⟨χ, restriction_eq_of_agreement U inf_le_left z χ χ₁ hχ,
    restriction_eq_of_agreement V inf_le_right z χ χ₂ (hχ.trans he)⟩

end AlgebraicGeometry.FiniteEtale
