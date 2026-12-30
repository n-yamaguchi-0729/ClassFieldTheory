/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Curves.ConstantChow
public import Nyll.ClassFieldTheory.HigherDimensional.Curves.ClassFieldTheory
public import Nyll.EtaleFundamentalGroups.GaloisCovers.DeckCycles
public import Nyll.EtaleFundamentalGroups.GaloisCovers.GaloisConstantExtension
public import Mathlib.FieldTheory.Finite.GaloisField

/-! # Descent from a principal deck sum on a constant cover -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve

namespace HigherDimensionalClassFieldTheory.Curves

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (c : X ⟶ Spec (.of k))
    [IsCurve k c] [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
variable (K : Type u) [Field K] [Finite K] [Algebra k K]

local notation "Y" => Limits.pullback c (ξ k K)
local notation "q" => Limits.pullback.snd c (ξ k K)
local notation "p" => Limits.pullback.fst c (ξ k K)

/-- On a constant cover of a geometrically integral curve, pullback after
pushforward is the sum over the entire deck group. -/
theorem constantChowPullback_push (b : ZeroCycle Y) :
    let := LocallyOfFiniteType.jacobsonSpace c
    let := LocallyOfFiniteType.jacobsonSpace q
    let _ : Module.Finite k K := .of_finite
    let W := mk p
    let _ : JacobsonSpace W.left := inferInstanceAs (JacobsonSpace ↥(Y : Scheme.{u}))
    ∀ [Fintype (Aut W)], constantChowPullback c K (ChowZero.classOf c (ZeroCycle.push p b)) =
      ChowZero.classOf q (∑ σ : Aut W, ZeroCycle.push (deckSchemeIso W σ).hom b) := by
  intro hX hY hK W hJ fin
  have : IsCurve K q := isCurve_constantExtension c K
  have := (‹IsCurve k c›).toIsVariety.toIsIntegral
  have := (‹IsCurve K q›).toIsVariety.toIsIntegral
  have : IsGalois W := (isGalois_and_natCard_aut_constantCover c K).1
  apply constantChowPullback_classOf c K
  exact sum_push_deck_apply W (fun z ↦ (q).finite_residueField_of_closed z) b

/-- A principal sum of deck translates gives a principal pushforward.
There is no multiplication by the covering degree in the conclusion. -/
theorem classOf_push_eq_zero_of_deck_sum (b : ZeroCycle Y) :
    let := LocallyOfFiniteType.jacobsonSpace c
    let := LocallyOfFiniteType.jacobsonSpace q
    let _ : Module.Finite k K := .of_finite
    let W := mk p
    let _ : JacobsonSpace W.left := inferInstanceAs (JacobsonSpace ↥(Y : Scheme.{u}))
    ∀ [Fintype (Aut W)],
      ChowZero.classOf q (∑ σ : Aut W, ZeroCycle.push (deckSchemeIso W σ).hom b) = 0 →
      ChowZero.classOf c (ZeroCycle.push p b) = 0 := by
  intro hX hY hK W hJ fin h
  apply constantChowPullback_injective c K
  rw [map_zero]
  exact (constantChowPullback_push c K b).trans h

/-- On the geometric part of the arithmetic abelianization, triviality of
the product of all deck translates implies triviality of the image downstairs. -/
theorem abelianFundamentalGroupHom_eq_one_of_deck_prod_eq_one
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ Y) :
    let hC := isCurve_constantExtension c K
    let _ := (‹IsCurve k c›).toIsVariety.toIsIntegral
    let _ := hC.toIsVariety.toIsIntegral
    let _ : Module.Finite k K := .of_finite
    let W := mk p
    let _ : ConnectedSpace W.left := inferInstanceAs (ConnectedSpace ↥(Y : Scheme.{u}))
    ∀ [Fintype (Aut W)] (g : TopologicalAbelianization π₁ᵉᵗ(y)),
      abelianArithmetic K (AlgebraicClosure K) q y g = 1 →
      ∏ σ : Aut W, abelianFundamentalGroupHom y (deckSchemeIso W σ).hom y g = 1 →
      abelianFundamentalGroupHom y p x g = 1 := by
  intro hC ix iy hK W hW fin g hg hd
  have hX := LocallyOfFiniteType.jacobsonSpace c
  have hY := LocallyOfFiniteType.jacobsonSpace q
  have h : abelianArithmetic K (AlgebraicClosure K) q y g =
      frobeniusPowers K (Multiplicative.ofAdd (0 : ℤ)) :=
    hg.trans (map_one (frobeniusPowers K)).symm
  obtain ⟨a, ⟨_, ha⟩, _⟩ := existsUnique_of_degree q y g 0 h
  obtain ⟨b, rfl⟩ := ChowZero.classOf_surjective q a
  rw [reciprocity_classOf] at ha
  rw [← ha] at hd ⊢
  let d (σ : Aut W) : Y ⟶ Y := (deckSchemeIso W σ).hom
  have hft (σ) : LocallyOfFiniteType (d σ) :=
    inferInstanceAs (LocallyOfFiniteType (deckSchemeIso W σ).hom)
  let t (σ : Aut W) := ZeroCycle.push (d σ) b
  have ht : ChowZero.classOf q (∑ σ, t σ) = 0 := by
    apply reciprocity_injective q y
    rw [map_zero, reciprocity_classOf]
    apply Additive.toMul.injective
    rw [map_sum, toMul_sum]
    exact (Finset.prod_congr rfl fun σ _ ↦
      (artin_push q y q y (d σ) b).symm).trans hd
  have hb := classOf_push_eq_zero_of_deck_sum c K b ht
  rw [artin_push q y c x, ← reciprocity_classOf, hb, map_zero]
  rfl

end HigherDimensionalClassFieldTheory.Curves
