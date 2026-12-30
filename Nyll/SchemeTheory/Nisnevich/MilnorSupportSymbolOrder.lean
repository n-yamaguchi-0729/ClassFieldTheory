/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportOrderPush
public import Nyll.SchemeTheory.Nisnevich.MilnorPrincipalUnits

/-! # Length of a relative Milnor symbol

In weight one the order of a rational function kills congruence
classes coming from the stalk, including when that stalk is singular.
Taking this order commutes with finite birational pushforward.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (x : X)

/-- The length-theoretic divisor coefficient in weight one. -/
def milnorOrder : K X.functionField 1 →+ ℤ where
  toFun a := X.ord ((unitsEquiv X.functionField a).toMul : X.functionField) x
  map_zero' := by
    rw [map_zero]
    exact congrFun Scheme.ord_one x
  map_add' a b := by
    rw [map_add]
    exact Scheme.ord_mul (unitsEquiv X.functionField a).toMul.ne_zero
      (unitsEquiv X.functionField b).toMul.ne_zero

theorem stalkCongruence_le_milnorOrder_ker :
    stalkCongruence I x 1 ≤ (milnorOrder x).ker := by
  intro a ha
  obtain ⟨u, _, h⟩ := (DVR.mem_principal X.functionField (I.stalkIdeal x) _).mp
    ((mem_fractionCongruence_one_iff (I.stalkIdeal x) X.functionField a).mp ha)
  change X.ord ((unitsEquiv X.functionField a).toMul : X.functionField) x = 0
  rw [← h]
  exact Scheme.ord_algebraMap_eq_zero_of_isUnit u.isUnit

/-- The same order on rational symbols modulo a local modulus. -/
def singularSymbolOrder : K X.functionField 1 ⧸ stalkCongruence I x 1 →+ ℤ :=
  QuotientAddGroup.lift _ (milnorOrder x) (stalkCongruence_le_milnorOrder_ker I x)

theorem singularSymbolOrder_mk (a : K X.functionField 1) :
    singularSymbolOrder I x (QuotientAddGroup.mk a) =
      X.ord ((unitsEquiv X.functionField a).toMul : X.functionField) x := rfl

theorem singularSymbolOrder_residue [IsDiscreteValuationRing (X.presheaf.stalk x)]
    (a : K X.functionField 1) :
    singularSymbolOrder I x (QuotientAddGroup.mk a) =
      intEquiv (X.residueField x) (stalkResidue x 0 a) :=
  (intEquiv_stalkResidue x a).symm

variable {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hdX : height (genericPoint X) = 1) (hdY : height (genericPoint Y) = 1)
    (f : Y ⟶ X) [IsFinite f] (hf : DenseRange f) (z : closedPoints X)

include hdX hdY in
theorem finsum_singularSymbolOrder (hb : IsBirational f)
    (a : K X.functionField 1 ⧸ stalkCongruence I z.val 1) :
    (∑ᶠ y : {y : closedPoints Y // f y.val = z.val},
      singularSymbolOrder (I.comap f) y.val.val (branchSymbolMap I f hf z.val
        y.val.val y.property 1 a) * (f.residueDegree y.val.val : ℤ)) =
      singularSymbolOrder I z.val a := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  refine Eq.trans ?_ (finsum_ord_of_birational hdX hdY f hf z hb
    (unitsEquiv X.functionField a).toMul)
  refine finsum_congr fun y => ?_
  exact congrArg (fun b : Additive Y.functionFieldˣ =>
    Y.ord (b.toMul : Y.functionField) y.val.val * (f.residueDegree y.val.val : ℤ))
    (DFunLike.congr_fun (map_toUnits (f.denseFieldMap hf)) a)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
