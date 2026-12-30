/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportSymbolOrder
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormalizationPoint

/-! # Degree-weighted pushforward of relative point classes in weight one -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] (hdX : height (genericPoint X) = 1)
    (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support) (x : closedPoints X)
    (h : Function.Bijective (singularPointMap hdX I hi x 1))

local notation "P" => PointH (relative (symbolsFunctor 1) I) x.val 1

/-- The order on local cohomology induced by the symbol presentation.
The presentation is known for normal curves and for henselian local curves. -/
def pointOrderOfBijective : (P) →+ ℤ :=
  (singularSymbolOrder I x.val).comp (AddEquiv.ofBijective _ h).symm.toAddMonoidHom

theorem pointOrderOfBijective_differential (a : K X.functionField 1) :
    pointOrderOfBijective hdX I hi x h (curveRelativeDifferential hdX hi 1 a x) =
      X.ord ((unitsEquiv X.functionField a).toMul : X.functionField) x.val :=
  congrArg (singularSymbolOrder I x.val)
    ((AddEquiv.ofBijective _ h).symm_apply_apply (QuotientAddGroup.mk a))

theorem pointOrderOfBijective_interior [IsNormal X] (hx : x.val ∉ I.support) (a : (P)) :
    pointOrderOfBijective hdX I hi x h a =
      intEquiv (X.residueField x.val) (relativeInteriorEquiv hdX I x hx 0 a) := by
  let := dvr_closedPoint hdX x
  obtain ⟨t, rfl⟩ := curveRelativeComponent_surjective hdX I hi x zero_lt_one a
  rw [curveRelativeComponent_apply, pointOrderOfBijective_differential]
  exact (intEquiv_stalkResidue x.val t).symm.trans
    (congrArg (intEquiv (X.residueField x.val))
      (relativeInteriorEquiv_curveRelativeDifferential hdX I hi x hx 0 t).symm)

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] [IsNormal Y]
    (hdY : height (genericPoint Y) = 1) (f : Y ⟶ X) [IsFinite f] (hf : DenseRange f)
    {R : Type u} [CommRing R] [HenselianLocalRing R] (e : Spec (.of R) ≅ X)

local notation "J" => I.comap f
local notation "hj" => comap_avoids_generic I f hf hi
local notation "B" => {y : closedPoints Y // f y.val = x.val}

/-- Compatibility with finite normalization, including at points of the modulus. -/
theorem finsum_pointOrder_of_birational (hb : IsBirational f) (a : (P)) :
    (∑ᶠ y : (B), pointOrderOfBijective hdY (J) (hj) y.val
      (singularPointMap_bijective_of_normal hdY (J) (hj) y.val zero_lt_one)
      (branchPointMap hdY I hi f hf x y.val y.property hdX e zero_lt_one a) *
        (f.residueDegree y.val.val : ℤ)) =
      pointOrderOfBijective hdX I hi x
        (singularPointMap_bijective_of_henselian hdX I hi x e zero_lt_one) a := by
  refine Eq.trans ?_ (finsum_singularSymbolOrder I hdX hdY f hf x hb
    (henselianCurvePointEquiv hdX I hi x e zero_lt_one a))
  refine finsum_congr fun y => ?_
  let b := branchSymbolMap I f hf x.val y.val.val y.property 1
    (henselianCurvePointEquiv hdX I hi x e zero_lt_one a)
  let m := AddEquiv.ofBijective _
    (singularPointMap_bijective_of_normal hdY (J) (hj) y.val zero_lt_one)
  exact congrArg (fun t => singularSymbolOrder (J) y.val.val t *
    (f.residueDegree y.val.val : ℤ)) (m.symm_apply_apply b)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
