/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverSections
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackFiberPoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps

/-!
# Lifts of pointed maps through finite étale covers

A geometric point fixed by the image of the source fundamental group
determines a unique lift to the actual target cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open CategoryTheory.Limits

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] finiteEtaleOverCategory finiteEtaleHasPullbacksAlong
attribute [local instance] finiteEtaleIsStableUnderBaseChangeAlong

universe u

variable {X Y : Scheme.{u}} [ConnectedSpace X]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- A point of the target cover fixed by the image of monodromy determines the
unique lift of a map with that value at the source point. -/
theorem existsUnique_lift_of_fixed_point
    (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (W : FiniteEtale Y) (b : Spec (.of Ω) ⟶ W.left) (hb : b ≫ W.hom = x ≫ f)
    (hfixed : ∀ g : π₁ᵉᵗ(x), fundamentalGroupHom f x g •
      ((fiberObjEquivHom (x ≫ f) W).symm (Over.homMk b hb)) =
        (fiberObjEquivHom (x ≫ f) W).symm (Over.homMk b hb)) :
    ∃! m : X ⟶ W.left, m ≫ W.hom = f ∧ x ≫ m = b := by
  let P := (FiniteEtale.pullback f).obj W
  let p₁ : P.left ⟶ W.left := Limits.pullback.fst W.hom f
  let p₂ : P.left ⟶ X := Limits.pullback.snd W.hom f
  let z : Spec (.of Ω) ⟶ P.left := Limits.pullback.lift b x hb
  have hz : z ≫ P.hom = x := Limits.pullback.lift_snd _ _ _
  have hz₁ : z ≫ p₁ = b := Limits.pullback.lift_fst _ _ _
  let v := (fiberObjEquivHom x P).symm (Over.homMk z hz)
  let w := (fiberObjEquivHom (x ≫ f) W).symm (Over.homMk b hb)
  let e := (pullbackFiberIso f x).app W
  have hpoint : e.hom v = w := by
    apply (fiberObjEquivHom (x ≫ f) W).injective
    apply Over.OverMorphism.ext
    change (fiberObjEquivHom (x ≫ f) W ((pullbackFiberIso f x).hom.app W v)).left =
      (fiberObjEquivHom (x ≫ f) W w).left
    rw [pullbackFiberIso_hom_fiberObjEquivHom_left]
    dsimp only [v, w]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hz₁
  have hfixedP (g : π₁ᵉᵗ(x)) : g • v = v := by
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    change (pullbackFiberIso f x).hom.app W (g.asIso.hom.app P v) = e.hom v
    rw [pullbackFiberIso_hom_fundamentalGroupHom_apply]
    change (fundamentalGroupHom f x g) • (e.hom v) = e.hom v
    rw [hpoint]
    exact hfixed g
  obtain ⟨s, ⟨hs, hxs⟩, hunique⟩ := existsUnique_section_of_fixed_point x P z hz hfixedP
  change s ≫ p₂ = 𝟙 X at hs
  have hp : p₁ ≫ W.hom = p₂ ≫ f := Limits.pullback.condition
  refine ⟨s ≫ p₁, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, hp, ← Category.assoc, hs, Category.id_comp]
  · rw [← Category.assoc, hxs, hz₁]
  · intro m hm
    let t : X ⟶ P.left := Limits.pullback.lift m (𝟙 X) (hm.1.trans (Category.id_comp f).symm)
    have ht₁ : t ≫ p₁ = m := Limits.pullback.lift_fst _ _ _
    have ht₂ : t ≫ p₂ = 𝟙 X := Limits.pullback.lift_snd _ _ _
    have hxt : x ≫ t = z := by
      apply Limits.pullback.hom_ext
      · change (x ≫ t) ≫ p₁ = z ≫ p₁
        rw [Category.assoc, ht₁, hm.2, hz₁]
      · change (x ≫ t) ≫ p₂ = z ≫ p₂
        rw [Category.assoc, ht₂, Category.comp_id]
        exact hz.symm
    rw [← ht₁, hunique t ⟨ht₂, hxt⟩]

/-- The lifting criterion for a map whose target geometric point is specified. -/
theorem existsUnique_pointed_lift_of_fixed_point
    (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y) (hxy : x ≫ f = y)
    (W : FiniteEtale Y) (b : Spec (.of Ω) ⟶ W.left) (hb : b ≫ W.hom = y)
    (hfixed : ∀ g : π₁ᵉᵗ(x), pointedFundamentalGroupHom f x y hxy g •
      ((fiberObjEquivHom y W).symm (Over.homMk b hb)) =
        (fiberObjEquivHom y W).symm (Over.homMk b hb)) :
    ∃! m : X ⟶ W.left, m ≫ W.hom = f ∧ x ≫ m = b := by
  subst y
  exact existsUnique_lift_of_fixed_point f x W b hb hfixed

end AlgebraicGeometry.FiniteEtale
