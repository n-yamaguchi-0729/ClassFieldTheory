/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormalization
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportHenselianCurve

/-! # Relative Milnor point groups on the normalization

At a singular henselian local point the quotient description gives
the map to any branch. On both sides it is compatible with the
localization differential. Off the modulus the result is computed
by the tame residue at the branch.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

attribute [local instance] smallNisnevichGrothendieck

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian Y]
    (hdY : height (genericPoint Y) = 1) (I : X.IdealSheafData)
    (hi : genericPoint X ∉ I.support) (f : Y ⟶ X) (hf : DenseRange f)
    (x : closedPoints X) (y : closedPoints Y) (he : f y.val = x.val) {d : ℕ}

local notation "J" => I.comap f
local notation "hj" => comap_avoids_generic I f hf hi
local notation "P" => PointH (relative (symbolsFunctor d) I) x.val 1
local notation "Q" => PointH (relative (symbolsFunctor d) (I.comap f)) y.val 1

/-- A rational class modulo singular congruences defines a local class
on every branch. -/
def branchSymbolToPoint (d : ℕ) :
    K X.functionField d ⧸ stalkCongruence I x.val d →+
      PointH (relative (symbolsFunctor d) (J)) y.val 1 :=
  (singularPointMap hdY (J) (hj) y d).comp (branchSymbolMap I f hf x.val y.val he d)

theorem branchSymbolToPoint_mk (a : K X.functionField d) :
    branchSymbolToPoint hdY I hi f hf x y he d (QuotientAddGroup.mk a) =
      curveRelativeDifferential hdY (hj) d (RingMilnor.map (f.denseFieldMap hf) d a) y := rfl

theorem branchSymbolToPoint_surjective [IsNormal Y] (hb : IsBirational f) (hn : 0 < d) :
    Function.Surjective (branchSymbolToPoint hdY I hi f hf x y he d) :=
  (singularPointMap_bijective_of_normal hdY (J) (hj) y hn).surjective.comp
    (branchSymbolMap_surjective I f hf x.val y.val he hb d)

variable [IsNoetherian X] (hdX : height (genericPoint X) = 1)
    {R : Type u} [CommRing R] [HenselianLocalRing R] (e : Spec (.of R) ≅ X) (hn : 0 < d)

/-- Pullback on local cohomology defined on the relative symbol presentations. -/
def branchPointMap : (P) →+ (Q) :=
  (branchSymbolToPoint hdY I hi f hf x y he d).comp
    (henselianCurvePointEquiv hdX I hi x e hn).toAddMonoidHom

theorem branchPointMap_differential (a : K X.functionField d) :
    branchPointMap hdY I hi f hf x y he hdX e hn (curveRelativeDifferential hdX hi d a x) =
      curveRelativeDifferential hdY (hj) d (RingMilnor.map (f.denseFieldMap hf) d a) y :=
  congrArg (branchSymbolToPoint hdY I hi f hf x y he d)
    (henselianCurvePointEquiv_differential hdX I hi x e hn a)

theorem branchPointMap_surjective [IsNormal Y] (hb : IsBirational f) :
    Function.Surjective (branchPointMap hdY I hi f hf x y he hdX e hn) :=
  (branchSymbolToPoint_surjective hdY I hi f hf x y he hb hn).comp
    (henselianCurvePointEquiv hdX I hi x e hn).surjective

theorem branchPointMap_residue [IsNormal Y] (hy : y.val ∉ (J).support)
    (n : ℕ) (a : K X.functionField (n + 1)) :
    let := dvr_closedPoint hdY y
    relativeInteriorEquiv hdY (J) y hy n
      (branchPointMap hdY I hi f hf x y he hdX e (Nat.succ_pos n)
        (curveRelativeDifferential hdX hi (n + 1) a x)) =
      stalkResidue y.val n (RingMilnor.map (f.denseFieldMap hf) (n + 1) a) := by
  let := dvr_closedPoint hdY y
  rw [branchPointMap_differential]
  exact relativeInteriorEquiv_curveRelativeDifferential hdY (J) (hj) y hy n _

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
