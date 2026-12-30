/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDivisorDepth
public import Nyll.SchemeTheory.Nisnevich.MilnorCurveApproximation

/-! # Weak approximation at singular points of a curve

Pass to a finite normalization and prescribe the same rational
function on every branch over each boundary point. The conductor
estimate descends the congruences to the original local rings. -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
    [IsNormal Y] [Y.IsSeparated] (hd : height (genericPoint X) = 1)
    (f : Y ⟶ X) [IsFinite f] (hb : IsBirational f)
    (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

include hd hb hi in
theorem exists_rational_approximation (a : X → K X.functionField 1) :
    ∃ b : K X.functionField 1, ∀ (x : X) (_ : x ∈ closedPoints X) (_ : x ∈ I.support),
      b - a x ∈ fractionCongruence X.functionField (I.stalkIdeal x) 1 := by
  have hf : DenseRange f := hb.isDominant.denseRange
  have hdY := height_genericPoint_finite_birational hd f hb
  let g := f.denseFieldMap hf
  obtain ⟨N, hN, h⟩ := exists_normalization_principal_depth hd f hb I hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let J := (I.comap f) ^ (n + 1)
  have he : J.support = (I.comap f).support := IdealSheafData.support_pow_succ _ _
  have hj : genericPoint Y ∉ J.support := he.symm ▸ comap_avoids_generic I f hf hi
  let t : BoundaryTerms J 0 := fun y =>
    QuotientAddGroup.mk (RingMilnor.map g 1 (a (f y.val.val)))
  obtain ⟨u, hu⟩ := boundaryDiagonal_surjective hdY J hj 0 t
  obtain ⟨b, rfl⟩ :=
    (map_bijective 1 g (denseFieldMap_bijective_of_birational f hf hb)).surjective u
  refine ⟨b, fun x hxc hx => ?_⟩
  rw [mem_fractionCongruence_one_iff]
  apply h x hxc hx
  intro y hy
  have hm : y.val ∈ J.support := by
    rw [he, IdealSheafData.support_comap]
    exact show f y.val ∈ I.support from hy.symm ▸ hx
  have hz : RingMilnor.map g 1 (b - a x) ∈
      fractionCongruence Y.functionField (J.stalkIdeal y.val) 1 := by
    have hr := congrFun hu ⟨y, hm⟩
    change (QuotientAddGroup.mk' _) (RingMilnor.map g 1 b) =
      (QuotientAddGroup.mk' _) (RingMilnor.map g 1 (a (f y.val))) at hr
    rw [hy, ← sub_eq_zero, ← map_sub, ← map_sub] at hr
    exact (QuotientAddGroup.eq_zero_iff _).mp hr
  rw [mem_fractionCongruence_one_iff, show J = (I.comap f) ^ (n + 1) from rfl,
    IdealSheafData.stalkIdeal_pow] at hz
  rw [show unitsEquiv _ (RingMilnor.map g 1 (b - a x)) =
    (Units.map g.toMonoidHom).toAdditive (unitsEquiv _ (b - a x)) from
    DFunLike.congr_fun (map_toUnits g) _] at hz
  exact hz

include hd hb hi in
theorem boundaryDiagonal_surjective_of_normalization :
    Function.Surjective (boundaryDiagonal I 0) := by
  classical
  intro c
  choose a ha using fun x : Boundary I => QuotientAddGroup.mk'_surjective _ (c x)
  let u : X → K X.functionField 1 := fun x =>
    if h : x ∈ closedPoints X ∧ x ∈ I.support then a ⟨⟨x, h.1⟩, h.2⟩ else 0
  obtain ⟨b, h⟩ := exists_rational_approximation hd f hb I hi u
  refine ⟨b, funext fun x => ?_⟩
  have e := h x.val.val x.val.property x.property
  have he : u x.val.val = a x := dite_eq_left ⟨x.val.property, x.property⟩
  rw [he] at e
  rw [boundaryDiagonal_apply, ← ha x, ← sub_eq_zero, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr e

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
