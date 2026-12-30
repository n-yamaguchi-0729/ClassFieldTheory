/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBranchNormStalk
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportOpenCycle
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroProjectiveLine

/-! # Norms and pushforward of the principal cycles of curves

The formula with residue-degree weights holds also on singular curves.
No separability hypothesis is needed on the extension of function fields. -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace Order RingMilnor Stacks.Chow

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (hdX : height (genericPoint X) = 1) (hdY : height (genericPoint Y) = 1)
    (f : Y ⟶ X) [IsFinite f] (hf : DenseRange f) (x : closedPoints X)

local notation "B" => {y : closedPoints Y // f y.val = x.val}

include hdX hdY in
theorem finsum_ord_denseFieldNorm [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (a : Y.functionFieldˣ) :
    (∑ᶠ y : (B), Y.ord a y.val.val * (f.residueDegree y.val.val : ℤ)) =
      X.ord (denseFieldNorm f hf a) x.val := by
  have : IsDominant f := ⟨hf⟩
  let := (f.denseFieldMap hf).toAlgebra
  have ha : algebraMap X.functionField Y.functionField = dominantFunctionFieldMap f :=
    functionFieldMap_eq_dominantFunctionFieldMap f
  have h := finsum_ord_mul_residueDegree_of_isFinite f ha a a.ne_zero x.val
    (coheight_closedPoint hdX x)
    (fun y hy => coheight_closedPoint hdY ⟨y, branch_closed hdX hdY f hf x y hy⟩)
  rw [← finsum_set_coe_eq_finsum_mem] at h
  let e : (B) ≃ (f.base ⁻¹' {x.val}) :=
    ⟨fun y => ⟨y.val.val, y.property⟩,
      fun y => ⟨⟨y.val, branch_closed hdX hdY f hf x y.val y.property⟩, y.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact (finsum_comp_equiv e (f := fun y => Y.ord a y.val *
    (f.residueDegree y.val : ℤ))).trans h

variable [IsNoetherian X] [IsNoetherian Y] [JacobsonSpace X]

include hdX hdY in
theorem push_milnorOrderCycle_norm (a : Additive Y.functionFieldˣ) :
    ZeroCycle.push f (milnorOrderCycle Y ((unitsEquiv Y.functionField).symm a)) =
      milnorOrderCycle X ((unitsEquiv X.functionField).symm
        (Additive.ofMul (denseFieldNorm f hf a.toMul))) := by
  ext x
  rw [push_apply_finsum, milnorOrderCycle_apply, AddEquiv.apply_symm_apply]
  simp only [milnorOrderCycle_apply, AddEquiv.apply_symm_apply]
  exact finsum_ord_denseFieldNorm hdX hdY f hf x a.toMul

attribute [local instance] open_cycle_jacobson

include hdX hdY in
theorem push_restrict_milnorOrderCycle_norm [JacobsonSpace Y] (U : X.Opens)
    (a : Additive Y.functionFieldˣ) :
    ZeroCycle.push (f ∣_ U) (restrictCycle (f ⁻¹ᵁ U)
      (milnorOrderCycle Y ((unitsEquiv Y.functionField).symm a))) =
      restrictCycle U (milnorOrderCycle X ((unitsEquiv X.functionField).symm
        (Additive.ofMul (denseFieldNorm f hf a.toMul)))) := by
  rw [← restrictCycle_push, push_milnorOrderCycle_norm hdX hdY f hf]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
