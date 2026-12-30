/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.RationalSections
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.FibreValue
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-! # Rational sections in an open subscheme

A test object over an open can also be used over the original scheme.
The two generic fibres are canonically isomorphic. This lets us work
on arbitrary affine charts of a nonaffine compactification.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.OpenBase

attribute [local instance] Scheme.smallNisnevichGrothendieck

open Stacks.EtaleCohomology (smallEtaleBaseChange)

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {K : Type u} [Field K] (p : Spec (.of K) ⟶ Y)
    {V W : Y.Etale}

/-- Regard an étale neighbourhood of the open as one of the ambient scheme. -/
abbrev test (V : Y.Etale) : X.Etale := Scheme.Etale.mk (V.hom ≫ j)

/-- The same morphism of neighbourhoods on the ambient scheme. -/
def testMap (f : W ⟶ V) : test j W ⟶ test j V :=
  MorphismProperty.Over.homMk f.left (by
    change f.left ≫ V.hom ≫ j = W.hom ≫ j
    rw [← Category.assoc]
    exact congrArg (fun i => i ≫ j) (show f.left ≫ V.hom = W.hom from
      MorphismProperty.Over.w f))

/-- Cancelling the inclusion in both legs leaves the fibre unchanged. -/
def fibreIso (V : Y.Etale) :
    pullback V.hom p ≅ pullback (test j V).hom (p ≫ j) :=
  IsLimit.conePointUniqueUpToIso (pullbackIsPullbackOfCompMono V.hom p j)
    (pullback.isLimit _ _)

@[reassoc]
theorem fibreIso_fst (V : Y.Etale) :
    (fibreIso j p V).hom ≫ pullback.fst (test j V).hom (p ≫ j) =
      pullback.fst V.hom p :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.left

@[reassoc]
theorem fibreIso_snd (V : Y.Etale) :
    (fibreIso j p V).hom ≫ pullback.snd (test j V).hom (p ≫ j) =
      pullback.snd V.hom p :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.right

/-- Restriction identifies the two groups of rational units. -/
def units (V : Y.Etale) :
    (rationalUnits (p ≫ j)).obj.obj (op (test j V)) ≃+ (rationalUnits p).obj.obj (op V) :=
  let e := Scheme.Γ.mapIso (fibreIso j p V).op
  ((unitSections ((smallEtaleBaseChange (p ≫ j)).obj (test j V))).trans
    (Units.mapEquiv e.commRingCatIsoToRingEquiv.toMulEquiv).toAdditive).trans
    (unitSections ((smallEtaleBaseChange p).obj V)).symm

theorem fibreValue_units (V : Y.Etale)
    (s : (rationalUnits (p ≫ j)).obj.obj (op (test j V))) :
    fibreValue p V (units j p V s) =
      (fibreIso j p V).hom.appTop (fibreValue (p ≫ j) (test j V) s) := rfl

theorem fibreValue_injective (V : Y.Etale) : Function.Injective (fibreValue p V) :=
  fun _ _ h => (unitSections ((smallEtaleBaseChange p).obj V)).injective
    (Additive.toMul.injective (Units.ext h))

theorem units_scalar (V : Y.Etale) (a : Additive Kˣ) :
    units j p V (rationalSection (p ≫ j) (test j V) a) = rationalSection p V a := by
  apply fibreValue_injective
  rw [fibreValue_units]
  have e := congrArg (fun f => Scheme.Hom.appTop f) (fibreIso_snd j p V)
  rw [Scheme.Hom.comp_appTop] at e
  exact ConcreteCategory.congr_hom e ((Scheme.ΓSpecIso (.of K)).inv a.toMul.val)

theorem fibreIso_comm (f : W ⟶ V) :
    (fibreIso j p W).hom ≫ ((smallEtaleBaseChange (p ≫ j)).map (testMap j f)).left =
      ((smallEtaleBaseChange p).map f).left ≫ (fibreIso j p V).hom := by
  let g : pullback W.hom p ⟶ pullback V.hom p := ((smallEtaleBaseChange p).map f).left
  let k : pullback (test j W).hom (p ≫ j) ⟶ pullback (test j V).hom (p ≫ j) :=
    ((smallEtaleBaseChange (p ≫ j)).map (testMap j f)).left
  have hf : g ≫ pullback.fst V.hom p = pullback.fst W.hom p ≫ f.left := pullback.lift_fst _ _ _
  have hs : g ≫ pullback.snd V.hom p = pullback.snd W.hom p := pullback.lift_snd _ _ _
  have hk : k ≫ pullback.fst (test j V).hom (p ≫ j) =
      pullback.fst (test j W).hom (p ≫ j) ≫ f.left := pullback.lift_fst _ _ _
  have ht : k ≫ pullback.snd (test j V).hom (p ≫ j) =
      pullback.snd (test j W).hom (p ≫ j) := pullback.lift_snd _ _ _
  change (fibreIso j p W).hom ≫ k = g ≫ (fibreIso j p V).hom
  apply pullback.hom_ext
  · rw [Category.assoc, hk, fibreIso_fst_assoc, Category.assoc, fibreIso_fst, hf]
  · rw [Category.assoc, ht, fibreIso_snd, Category.assoc, fibreIso_snd, hs]

theorem units_map (f : W ⟶ V) (s : (rationalUnits (p ≫ j)).obj.obj (op (test j V))) :
    units j p W ((rationalUnits (p ≫ j)).obj.map (testMap j f).op s) =
      (rationalUnits p).obj.map f.op (units j p V s) := by
  apply fibreValue_injective
  let g : pullback W.hom p ⟶ pullback V.hom p := ((smallEtaleBaseChange p).map f).left
  let k : pullback (test j W).hom (p ≫ j) ⟶ pullback (test j V).hom (p ≫ j) :=
    ((smallEtaleBaseChange (p ≫ j)).map (testMap j f)).left
  have e : k.appTop ≫ (fibreIso j p W).hom.appTop =
      (fibreIso j p V).hom.appTop ≫ g.appTop :=
    (Scheme.Hom.comp_appTop (fibreIso j p W).hom k).symm.trans
      ((congrArg (fun a : pullback W.hom p ⟶ pullback (test j V).hom (p ≫ j) =>
        a.appTop) (fibreIso_comm j p f)).trans (Scheme.Hom.comp_appTop g (fibreIso j p V).hom))
  exact ConcreteCategory.congr_hom e (fibreValue (p ≫ j) (test j V) s)

end HigherDimensionalClassFieldTheory.KatoSaito.OpenBase
