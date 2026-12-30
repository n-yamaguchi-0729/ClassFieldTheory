/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Interpolation
import Nyll.EtaleFundamentalGroups.GeometricFiber.CharacterGluing
import Nyll.SchemeTheory.CategoryTheory.MorphismPropertyPullbackIso
import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalFrobenius
import Nyll.SchemeTheory.Morphisms.ArithmeticRegular

/-! # Gluing the interpolating characters on overlapping opens -/

public section

universe u v

open CategoryTheory ProCGroups.Abelian AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (.of (ULift.{u} ℤ))}
    [LocallyOfFiniteType p] [IsSeparated p] [QuasiCompact p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    {φ : Classes p →+ T} {i : Y ⟶ X}

local notation "A" z:max => Additive (TopologicalAbelianization π₁ᵉᵗ(z))

private theorem pointed_value [IsIntegral Y] {U : Y.Opens} [IsIntegral U.toScheme]
    {y : Spec (.of Ω) ⟶ Y} {u : Spec (.of Ω) ⟶ U}
    (hu : u ≫ U.ι = y) (χ : π₁ᵉᵗ(y) →ₜ* Multiplicative T)
    {ψ : A u →+ T} (h : Matches p φ (U.ι ≫ i) ψ)
    (he : ∀ g : π₁ᵉᵗ(u), (χ (pointedFundamentalGroupHom U.ι u y hu g)).toAdd =
      ψ (Additive.ofMul (TopologicalAbelianization.mk _ g)))
    {F : Type u} [Field F] [Finite F] (a : Spec (.of F) ⟶ Y) (ha : Set.range a ⊆ U) :
    (TopologicalAbelianization.lift χ (fieldPointFrobenius y a)).toAdd =
      φ (fieldClass p (a ≫ i)) := by
  subst y
  let b := IsOpenImmersion.lift U.ι a (by rwa [Scheme.Opens.range_ι])
  have hb : b ≫ U.ι = a := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨g, hg⟩ := exists_fieldFrobenius u b
  have hv := he g
  rw [hg.abelian, h, ← Category.assoc, hb, pointedFundamentalGroupHom_apply] at hv
  rw [← hb, ← (hg.map U.ι).abelian, Category.assoc, ← Category.assoc b, hb]
  exact hv

variable [IsIntegral Y] (q : Y ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType q] [IsSeparated q] [IsDominant q] [QuasiCompact q]

local notation "i₁" U:max V:max => Y.homOfLE (inf_le_left : U ⊓ V ≤ U)
local notation "i₂" U:max V:max => Y.homOfLE (inf_le_right : U ⊓ V ≤ V)

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

include q in
/-- Agreement on the intersection is automatic by Frobenius density.
The two characters therefore extend over a union which covers the test scheme. -/
theorem interpolates_of_sup_eq_top (hY : IsRegular Y) (U V : Y.Opens)
    [IsIntegral U.toScheme] [IsIntegral V.toScheme] (hs : U ⊔ V = ⊤)
    (hU : Interpolates p φ (U.ι ≫ i)) (hV : Interpolates p φ (V.ι ≫ i)) :
    Interpolates p φ i := by
  have := q.arithmetic_noetherian
  have := isNormal_of_isRegular Y hY
  have := IsNormalIntegral.of_stalks Y (IsNormal.stalk_normal (X := Y))
  have hp : (pullback (U ⊔ V).ι).EssSurj := by
    rw [hs]
    let E : FiniteEtale Y ≌ FiniteEtale (⊤ : Y.Opens).toScheme :=
      MorphismProperty.Over.pullbackIso (@IsFiniteEtale : MorphismProperty Scheme.{u}) ⊤
        Y.topIso.symm
    have : (pullback (⊤ : Y.Opens).ι).IsEquivalence := E.isEquivalence_functor
    infer_instance
  have hu : (U : Set Y).Nonempty := ⟨_, (Classical.arbitrary U.toScheme).property⟩
  have hv : (V : Set Y).Nonempty := ⟨_, (Classical.arbitrary V.toScheme).property⟩
  obtain ⟨a, ha⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen hu hv
  let R := (U ⊓ V : Y.Opens)
  have : Nonempty R.toScheme := ⟨⟨a, ha⟩⟩
  have : IsIntegral R.toScheme := isIntegral_of_isOpenImmersion R.ι
  have := Scheme.Hom.isDominant_of_isOpenImmersion R.ι
  have := isNormal_of_isRegular _ (hY.restrict R)
  let z := R.toScheme.algClosedPointHom ⟨a, ha⟩
  let u := z ≫ i₁ U V
  let v := z ≫ i₂ U V
  obtain ⟨f, hf, ef⟩ := hU _ u
  obtain ⟨g, hg, eg⟩ := hV _ v
  let f' : TopologicalAbelianization π₁ᵉᵗ(u) →ₜ* Multiplicative T :=
    ⟨f.toMultiplicativeRight, hf⟩
  let g' : TopologicalAbelianization π₁ᵉᵗ(v) →ₜ* Multiplicative T :=
    ⟨g.toMultiplicativeRight, hg⟩
  let α := f'.comp (TopologicalAbelianization.mkₜ _)
  let β := g'.comp (TopologicalAbelianization.mkₜ _)
  have he : α.comp (fundamentalGroupHom (i₁ U V) z) = β.comp (fundamentalGroupHom (i₂ U V) z) := by
    apply DFunLike.coe_injective
    refine (dense_fieldFrobeniusElements (R.ι ≫ q) z).denseRange_subtypeVal.equalizer
      (ContinuousMonoidHom.continuous_toFun _) (ContinuousMonoidHom.continuous_toFun _) ?_
    funext ⟨γ, F, _, _, x, hx⟩
    apply Multiplicative.toAdd.injective
    change f (Additive.ofMul (TopologicalAbelianization.mk _
      (fundamentalGroupHom (i₁ U V) z γ))) = g (Additive.ofMul (TopologicalAbelianization.mk _
      (fundamentalGroupHom (i₂ U V) z γ)))
    rw [(hx.map _).abelian, (hx.map _).abelian, ef, eg]
    simp only [Category.assoc, ← Category.assoc (Y.homOfLE _), Scheme.homOfLE_ι]
  obtain ⟨χ, hχ, hχ'⟩ := exists_character_extension_of_essSurj_sup U V hp z α β he
  let ψ := TopologicalAbelianization.lift χ
  have hh : Matches p φ i ψ.toMonoidHom.toAdditiveLeft := by
    intro F _ _ x
    have hx : x default ∈ U ⊔ V := by rw [hs]; trivial
    rcases hx with hx | hx
    · exact pointed_value _ χ ef (fun a => DFunLike.congr_fun hχ a) x
        (Set.range_subset_iff.mpr fun b => (Subsingleton.elim default b) ▸ hx)
    · exact pointed_value _ χ eg (fun a => DFunLike.congr_fun hχ' a) x
        (Set.range_subset_iff.mpr fun b => (Subsingleton.elim default b) ▸ hx)
  exact hh.interpolates ψ.continuous

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
