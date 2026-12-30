/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBranchNormStalk
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurveImage
public import Nyll.SchemeTheory.Nisnevich.PunctureIntegralComponent
public import StacksFrontier.AlgebraicGeometry.Chow.PointClosureSummandIdentity

/-! # Pullback of rational functions on a reduced point closure -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Additive

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}}

open Stacks.Chow Puncture

attribute [local instance] isIntegral_integralComponentAt

theorem fiberStalkMap_comp {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) (z : Z)
    {y : Y} {x : X} (hy : g z = y) (hx : f y = x) :
    fiberStalkMap (g ≫ f) z ((congrArg f hy).trans hx) =
      (fiberStalkMap g z hy).comp (fiberStalkMap f y hx) := by
  subst x y
  exact congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp g f z)

theorem fiberStalkMap_congr {f g : Y ⟶ X} (h : f = g) (y : Y)
    {x : X} (hf : f y = x) (hg : g y = x) :
    fiberStalkMap f y hf = fiberStalkMap g y hg := by
  subst g
  rfl

theorem fiberStalkMap_specializes (f : Y ⟶ X) (y : Y) {x : X} (h : f y = x)
    (hs : f y ⤳ x) (a : X.presheaf.stalk x) :
    fiberStalkMap f y h a = f.stalkMap y (X.presheaf.stalkSpecializes hs a) := by
  subst x
  rw [fiberStalkMap_rfl, TopCat.Presheaf.stalkSpecializes_refl]
  rfl

theorem componentField_symm_residue (x : X) (t : (integralComponentAt x).subscheme)
    (h : (integralComponentAt x).subschemeι t = x) (a : X.presheaf.stalk x) :
    (functionFieldIntegralComponentEquiv x).symm (X.residue x a) =
      algebraMap ((integralComponentAt x).subscheme.presheaf.stalk t)
        (integralComponentAt x).subscheme.functionField
        (fiberStalkMap (integralComponentAt x).subschemeι t h a) := by
  have hs : (integralComponentAt x).subschemeι t ⤳ x := specializes_of_eq h
  have hs' : x ⤳ (integralComponentAt x).subschemeι t := specializes_of_eq h.symm
  refine (RingEquiv.symm_apply_eq (functionFieldIntegralComponentEquiv x)).mpr ?_
  rw [fiberStalkMap_specializes _ _ h hs]
  refine Eq.trans ?_ (pointClosureFunctionFieldEquiv_algebraMap_stalkMap x t hs'
    (X.presheaf.stalkSpecializes hs a)).symm
  have e := ConcreteCategory.congr_hom
    ((X.presheaf.stalkSpecializes_comp hs' hs).trans (X.presheaf.stalkSpecializes_refl x)) a
  exact congrArg (X.residue x) e.symm

theorem componentField_symm_map (f : Y ⟶ X) (w : Y)
    (hf : DenseRange (integralComponentMap f w)) (b : X.residueField (f w)) :
    (integralComponentMap f w).denseFieldMap hf
        ((functionFieldIntegralComponentEquiv (f w)).symm b) =
      (functionFieldIntegralComponentEquiv w).symm (f.residueFieldMap w b) := by
  let g := integralComponentMap f w
  let i := (integralComponentAt (f w)).subschemeι
  let j := (integralComponentAt w).subschemeι
  obtain ⟨t, ht⟩ : ∃ t, j t = w := ⟨_, genericPointOf_integralComponentAt w⟩
  have e : g ≫ i = j ≫ f := integralComponentMap_subschemeι f w
  have he : i (g t) = f w := (congrArg (fun k : (integralComponentAt w).subscheme ⟶ X =>
    k t) e).trans (congrArg f ht)
  have hsf : (g.stalkMap t).hom.comp (fiberStalkMap i (g t) he) =
      (fiberStalkMap j t ht).comp (f.stalkMap w).hom := by
    exact (fiberStalkMap_comp i g t rfl he).symm.trans
      ((fiberStalkMap_congr e t _ _).trans (fiberStalkMap_comp f j t ht rfl))
  obtain ⟨a, rfl⟩ := X.residue_surjective (f w) b
  refine (congrArg (g.denseFieldMap hf) (componentField_symm_residue (f w) (g t) he a)).trans ?_
  refine (g.functionFieldMap_algebraMap_stalk hf t _).trans ?_
  refine (congrArg (algebraMap _ (integralComponentAt w).subscheme.functionField)
    (RingHom.congr_fun hsf a)).trans ?_
  refine (componentField_symm_residue w t ht (f.stalkMap w a)).symm.trans ?_
  exact congrArg (functionFieldIntegralComponentEquiv w).symm
    (ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap f w) a).symm

theorem curveFunction_map (f : Y ⟶ X) (w : Y)
    (hf : DenseRange (integralComponentMap f w)) (a : K (X.residueField (f w)) 1) :
    Units.map ((integralComponentMap f w).denseFieldMap hf).toMonoidHom
        (curveFunction (f w) a).toMul =
      (curveFunction w (RingMilnor.map (f.residueFieldMap w).hom 1 a)).toMul := by
  apply Units.ext
  have h := DFunLike.congr_fun (map_toUnits (f.residueFieldMap w).hom) a
  change unitsEquiv _ (RingMilnor.map _ 1 a) =
    (Units.map (f.residueFieldMap w).hom.toMonoidHom).toAdditive (unitsEquiv _ a) at h
  refine (componentField_symm_map f w hf (unitsEquiv _ a).toMul).trans ?_
  exact congrArg (functionFieldIntegralComponentEquiv w).symm
    (congrArg (fun x : Additive (Y.residueField w)ˣ => (x.toMul : Y.residueField w)) h.symm)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
