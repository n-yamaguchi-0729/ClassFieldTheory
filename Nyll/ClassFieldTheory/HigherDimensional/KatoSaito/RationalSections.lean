/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.DivisorBoundary

/-! # Rational sections of the divisor sheaf -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {I J L : X.IdealSheafData}

open Stacks.EtaleCohomology (smallEtaleBaseChange)

variable {K : Type u} [Field K] (p : Spec (.of K) ⟶ X)

/-- A nonzero element of the field gives units on the generic fibres
of every étale test scheme. -/
def rationalSection (V : X.Etale) :
    Additive Kˣ →+ (rationalUnits p).obj.obj (op V) :=
  (unitSections ((smallEtaleBaseChange p).obj V)).symm.toAddMonoidHom.comp
    (Units.map (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      (pullback.snd V.hom p).appTop).hom.toMonoidHom)).toAdditive

theorem rationalSection_map {V W : X.Etale} (f : V ⟶ W) (a : Additive Kˣ) :
    (rationalUnits p).obj.map f.op (rationalSection p W a) = rationalSection p V a := by
  let k := ((smallEtaleBaseChange p).map f).left
  have h : k ≫ pullback.snd W.hom p = pullback.snd V.hom p := pullback.lift_snd _ _ _
  have e : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (pullback.snd V.hom p).appTop =
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (pullback.snd W.hom p).appTop) ≫ k.appTop := by
    exact (congrArg (fun l : pullback V.hom p ⟶ Spec (CommRingCat.of K) =>
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ l.appTop) h.symm).trans
      ((congrArg (fun l => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ l)
        (Scheme.Hom.comp_appTop k (pullback.snd W.hom p))).trans (Category.assoc _ _ _).symm)
  apply (unitSections ((smallEtaleBaseChange p).obj V)).injective
  apply Additive.toMul.injective
  apply Units.ext
  exact (ConcreteCategory.congr_hom e a.toMul.val).symm

/-- At the terminal object the rational section map is an isomorphism. -/
def globalRational :
    Additive Kˣ ≃+ (rationalUnits p).obj.obj (op (baseObject X)) :=
  let e := (Scheme.ΓSpecIso (CommRingCat.of K)).symm ≪≫
    Scheme.Γ.mapIso (asIso (pullback.snd (𝟙 X) p)).op
  (Units.mapEquiv e.commRingCatIsoToRingEquiv.toMulEquiv).toAdditive.trans
    (unitSections ((smallEtaleBaseChange p).obj (baseObject X))).symm

theorem globalRational_apply (a : Additive Kˣ) :
    globalRational p a = rationalSection p (baseObject X) a := rfl

/-- A principal divisor on any test scheme, from a scalar in the generic field. -/
def scalarDivisor (I : X.IdealSheafData) (V : X.Etale) :
    Additive Kˣ →+ (divisorSheaf p I).obj.obj (op V) :=
  ((principal p I).hom.app (op V)).hom.comp (rationalSection p V)

theorem scalarDivisor_map (I : X.IdealSheafData) {V W : X.Etale} (f : V ⟶ W)
    (a : Additive Kˣ) :
    (divisorSheaf p I).obj.map f.op (scalarDivisor p I W a) = scalarDivisor p I V a := by
  change (divisorSheaf p I).obj.map f.op
    ((principal p I).hom.app (op W) (rationalSection p W a)) = _
  rw [← NatTrans.naturality_apply (principal p I).hom, rationalSection_map]
  rfl

end HigherDimensionalClassFieldTheory.KatoSaito
