/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportOrder
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormalization
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormal
public import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.NormalizationDescent
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroProjectiveLine

/-! # Weight-one residues over a singular curve point

On a finite normalization the sum of the branch residues with
residue-degree weights is the length-theoretic order downstairs.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace Order RingMilnor Stacks.Chow

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (hdX : height (genericPoint X) = 1) (hdY : height (genericPoint Y) = 1)
    (f : Y ⟶ X) (hf : DenseRange f) (x : closedPoints X)

include hdX hdY hf in
theorem branch_closed (y : Y) (hy : f y = x.val) : y ∈ closedPoints Y := by
  refine mem_closedPoints_iff.mpr (isClosed_of_strict_specialization hdY.le
    (genericPoint_specializes y) ?_)
  intro he
  have hx : x.val = genericPoint X := hy.symm.trans
    ((congrArg f he.symm).trans (f.map_genericPoint_of_denseRange hf))
  exact (genericOne hdX).not_isClosed
    (show IsClosed ({genericPoint X} : Set X) from hx ▸ mem_closedPoints_iff.mp x.property)

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsFinite f]

local notation "B" => {y : closedPoints Y // f y.val = x.val}

include hdX hdY in
theorem finsum_ord_of_birational (hb : IsBirational f) (a : X.functionFieldˣ) :
    (∑ᶠ y : (B), Y.ord (f.denseFieldMap hf a) y.val.val * (f.residueDegree y.val.val : ℤ)) =
      X.ord a x.val := by
  have : IsDominant f := ⟨hf⟩
  let := (f.denseFieldMap hf).toAlgebra
  have ha : algebraMap X.functionField Y.functionField = dominantFunctionFieldMap f :=
    functionFieldMap_eq_dominantFunctionFieldMap f
  have hb' : Function.Bijective (algebraMap X.functionField Y.functionField) :=
    denseFieldMap_bijective_of_birational f hf hb
  have h := finsum_ord_mul_residueDegree_of_isFinite f ha
    (algebraMap X.functionField Y.functionField a)
    ((map_ne_zero_iff _ hb'.injective).mpr a.ne_zero) x.val (coheight_closedPoint hdX x)
    (fun y hy => coheight_closedPoint hdY ⟨y, branch_closed hdX hdY f hf x y hy⟩)
  rw [norm_algebraMap_of_bijective hb' (a : X.functionField),
    ← finsum_set_coe_eq_finsum_mem] at h
  let e : (B) ≃ (f.base ⁻¹' {x.val}) :=
    ⟨fun y => ⟨y.val.val, y.property⟩,
      fun y => ⟨⟨y.val, branch_closed hdX hdY f hf x y.val y.property⟩, y.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  exact (finsum_comp_equiv e (f := fun y => Y.ord (f.denseFieldMap hf a) y.val *
    (f.residueDegree y.val : ℤ))).trans h

variable [IsNormal Y]

include hdX in
theorem finsum_stalkResidue_of_birational (hb : IsBirational f) (a : K X.functionField 1) :
    (∑ᶠ y : (B), let := dvr_closedPoint hdY y.val
      intEquiv (Y.residueField y.val.val) (stalkResidue y.val.val 0
        (RingMilnor.map (f.denseFieldMap hf) 1 a)) * (f.residueDegree y.val.val : ℤ)) =
      X.ord ((unitsEquiv X.functionField a).toMul : X.functionField) x.val := by
  refine Eq.trans ?_ (finsum_ord_of_birational hdX hdY f hf x hb
    (unitsEquiv X.functionField a).toMul)
  refine finsum_congr fun y => ?_
  let := dvr_closedPoint hdY y.val
  dsimp only
  rw [intEquiv_stalkResidue]
  exact congrArg (fun b : Additive Y.functionFieldˣ =>
    Y.ord (b.toMul : Y.functionField) y.val.val * (f.residueDegree y.val.val : ℤ))
    (DFunLike.congr_fun (map_toUnits (f.denseFieldMap hf)) a)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
