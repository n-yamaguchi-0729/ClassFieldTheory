/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.BranchNormFinite
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportFiberDepth
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportClosedGerm

/-! # Stalk maps and norm on fibres of a finite morphism of curves -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry IsLocalRing Additive

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}}

section Stalk

variable (f : Y ⟶ X) {x : X} (y : Y) (hy : f y = x)

/-- The map on local rings, written over a fixed point of the base. -/
def fiberStalkMap : X.presheaf.stalk x →+* Y.presheaf.stalk y :=
  (f.stalkPushforwardOfEq y hy).hom.comp
    (algebraMap (X.presheaf.stalk x) (f.pushforwardStalk x))

theorem fiberStalkMap_rfl :
    fiberStalkMap f y rfl = (f.stalkMap y).hom := by
  rfl

instance : IsLocalHom (fiberStalkMap f y hy) := by
  subst x
  rw [fiberStalkMap_rfl]
  infer_instance

theorem stalkIdeal_fiberStalkMap (I : X.IdealSheafData) :
    (I.stalkIdeal x).map (fiberStalkMap f y hy) = (I.comap f).stalkIdeal y := by
  subst x
  rw [fiberStalkMap_rfl, IdealSheafData.stalkIdeal_comap]

theorem fiberStalkMap_pointed
    (hm : (maximalIdeal (X.presheaf.stalk (f y))).map (f.stalkMap y).hom =
      maximalIdeal (Y.presheaf.stalk y))
    (hs : Function.Surjective (ResidueField.map (f.stalkMap y).hom)) :
    (maximalIdeal (X.presheaf.stalk x)).map (fiberStalkMap f y hy) =
      maximalIdeal (Y.presheaf.stalk y) ∧
    Function.Surjective (ResidueField.map (fiberStalkMap f y hy)) := by
  subst x
  exact ⟨hm, hs⟩

end Stalk

variable [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsNormal X] [IsNormal Y]
    (hdX : height (genericPoint X) = 1) (hdY : height (genericPoint Y) = 1)
    (f : Y ⟶ X) [IsFinite f] (hf : DenseRange f)
    (x : closedPoints X) (I : X.IdealSheafData)

local notation "B" => {y : closedPoints Y // f y.val = x.val}
local notation "g" => Units.map (RingHom.toMonoidHom (f.denseFieldMap hf))

/-- The norm on nonzero rational functions associated to a finite dominant map. -/
def denseFieldNorm : Y.functionFieldˣ →* X.functionFieldˣ :=
  letI := (f.denseFieldMap hf).toAlgebra
  Units.map (Algebra.norm X.functionField (S := Y.functionField))

/-- The closed points over a closed point are the maximal ideals of the direct image stalk. -/
def fiberClosedEquiv : MaximalSpectrum (f.pushforwardStalk x.val) ≃ (B) where
  toFun p :=
    let b := (f.fiberEquivMaximalSpectrum x.val).symm p
    ⟨⟨b.val, branch_closed hdX hdY f hf x _ b.property⟩, b.property⟩
  invFun b := f.fiberEquivMaximalSpectrum x.val ⟨b.val.val, b.property⟩
  left_inv := (f.fiberEquivMaximalSpectrum x.val).apply_symm_apply
  right_inv b := Subtype.ext (Subtype.ext (congrArg (fun t : {y : Y // f y = x.val} => t.val)
    ((f.fiberEquivMaximalSpectrum x.val).symm_apply_apply ⟨b.val.val, b.property⟩)))

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
