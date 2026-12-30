/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportSymbolOrder
public import Nyll.SchemeTheory.Cycles.Zero.Pushforward
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.Basic

/-! # The weight-one Milnor cycle on a possibly singular curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- Pushforward at a closed point is the sum of the coefficients over
the fibre, weighted by residue-field degree. -/
theorem push_apply_finsum [JacobsonSpace X] [LocallyOfFiniteType f]
    (z : ZeroCycle Y) (x : closedPoints X) :
    ZeroCycle.push f z x =
      ∑ᶠ y : {y : closedPoints Y // f y.val = x.val},
        z y.val * (f.residueDegree y.val.val : ℤ) := by
  classical
  let s := {y : closedPoints Y | f y.val = x.val}
  let c := fun y : closedPoints Y => z y * (f.residueDegree y.val : ℤ)
  change _ = ∑ᶠ y : s, c y
  rw [finsum_set_coe_eq_finsum_mem, finsum_mem_def, ZeroCycle.push, ZeroCycle.lift_apply,
    Finsupp.sum_apply, Finsupp.sum]
  have hs : Function.support (s.indicator c) ⊆ z.support := by
    intro y hy
    apply Finsupp.mem_support_iff.mpr
    intro hz
    apply hy
    by_cases h : y ∈ s
    · rw [Set.indicator_of_mem h]
      exact (congrArg (· * (f.residueDegree y.val : ℤ)) hz).trans (zero_mul _)
    exact Set.indicator_of_notMem h _
  rw [finsum_eq_sum_of_support_subset _ hs]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_apply, smul_apply, ZeroCycle.point]
  by_cases hy : y ∈ s
  · have e : f.onClosedPoints y = x := Subtype.ext hy
    rw [Set.indicator_of_mem hy, e, Finsupp.single_eq_same, nsmul_eq_mul, mul_one, zsmul_eq_mul,
      Int.cast_id]
  have e : f.onClosedPoints y ≠ x := fun h => hy (congrArg Subtype.val h)
  rw [Set.indicator_of_notMem hy, Finsupp.single_eq_of_ne e.symm, smul_zero, smul_zero]

variable (X) [IsIntegral X] [IsNoetherian X]

/-- Principal cycle from the local lengths, with no regularity hypothesis. -/
def milnorOrderCycle : K X.functionField 1 →+ ZeroCycle X where
  toFun a := Finsupp.ofSupportFinite (fun x : closedPoints X => milnorOrder x.val a)
    ((Stacks.Chow.finite_support_ord ((unitsEquiv X.functionField a).toMul : X.functionField)) |>
      Set.Finite.preimage Subtype.val_injective.injOn)
  map_zero' := Finsupp.ext fun x => map_zero (milnorOrder x.val)
  map_add' a b := Finsupp.ext fun x => map_add (milnorOrder x.val) a b

theorem milnorOrderCycle_apply (a : K X.functionField 1) (x : closedPoints X) :
    milnorOrderCycle X a x = X.ord ((unitsEquiv X.functionField a).toMul : X.functionField) x.val :=
  rfl

variable {X} [IsIntegral Y] [IsNoetherian Y] [JacobsonSpace X] [IsFinite f]
    (hdX : height (genericPoint X) = 1) (hdY : height (genericPoint Y) = 1)
    (hf : DenseRange f) (hb : IsBirational f)

include hdX hdY hb in
theorem push_milnorOrderCycle (a : K X.functionField 1) :
    ZeroCycle.push f (milnorOrderCycle Y (RingMilnor.map (f.denseFieldMap hf) 1 a)) =
      milnorOrderCycle X a := by
  ext x
  rw [push_apply_finsum]
  refine Eq.trans ?_ (finsum_ord_of_birational hdX hdY f hf x hb
    (unitsEquiv X.functionField a).toMul)
  refine finsum_congr fun y => ?_
  exact congrArg (fun b : Additive Y.functionFieldˣ =>
    Y.ord (b.toMul : Y.functionField) y.val.val * (f.residueDegree y.val.val : ℤ))
    (DFunLike.congr_fun (map_toUnits (f.denseFieldMap hf)) a)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
