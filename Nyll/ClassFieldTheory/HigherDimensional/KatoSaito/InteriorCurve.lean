/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InteriorMoving
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeInterior
public import Nyll.SchemeTheory.Nisnevich.MilnorTameLow

/-! # The canonical local degree and the cycle map on a normal curve -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicGeometry.Scheme.Nisnevich
open scoped DirectSum

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U : X.Opens}

open MilnorSupport RingMilnor Order

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    (hd : height (genericPoint X) = 1)

/-- Local degree on a normal curve, normalized by the tame residue
of a uniformizer. It is defined independently of the modulus. -/
def curvePointDegree (x : closedPoints U.toScheme) : InteriorPointH x 1 ≃+ ℤ :=
  let y := U.ι.onClosedPoints x
  let := dvr_closedPoint hd y
  (pointResidueEquivCurve hd y 0).trans (intEquiv _)

variable (I : Modulus U) (hi : genericPoint X ∉ I.val.support)

theorem curvePointDegree_differential (x : closedPoints U.toScheme)
    (a : K X.functionField 1) :
    let := dvr_closedPoint hd (U.ι.onClosedPoints x)
    interiorCoordinate (curvePointDegree hd) I x
      (curveRelativeDifferential hd hi 1 a (U.ι.onClosedPoints x)) =
      intEquiv _ (stalkResidue (U.ι.onClosedPoints x).val 0 a) := by
  intro dvr
  exact congrArg (intEquiv _) (relativeInteriorEquiv_curveRelativeDifferential
    hd I.val hi (U.ι.onClosedPoints x) ((isModulus_iff U _).mp I.property _ x.val.property) 0 a)

theorem curvePointDegree_order (x : closedPoints U.toScheme)
    {π : X.presheaf.stalk (U.ι.onClosedPoints x).val} (hπ : Irreducible π)
    (a : K X.functionField 1) :
    let := dvr_closedPoint hd (U.ι.onClosedPoints x)
    interiorCoordinate (curvePointDegree hd) I x
      (curveRelativeDifferential hd hi 1 a (U.ι.onClosedPoints x)) =
      DVR.ord X.functionField hπ (unitsEquiv X.functionField a).toMul := by
  intro dvr
  exact (curvePointDegree_differential hd I hi x a).trans (intEquiv_tameResidue _ hπ a)

/-- The relations among interior cycles are the principal classes
of function-field elements, tested in relative local cohomology. -/
theorem curveInteriorCycle_eq_zero_iff (a : ZeroCycle U.toScheme) :
    interiorCycle (curvePointDegree hd) I a = 0 ↔
    ∃ f : X.functionFieldˣ,
      curveRelativeDifferential hd hi 1 ((unitsEquiv X.functionField).symm (Additive.ofMul f)) =
        interiorCycleLift (curvePointDegree hd) I a := by
  have h : (interiorCycle (curvePointDegree hd) I).ker =
      (curveRelativeDifferential hd hi 1).range.comap
        (interiorCycleLift (curvePointDegree hd) I) := by
    rw [curveRelativeDifferential_range, curveDifferential_range]
    exact interiorCycle_ker (curve_dimension hd) _ I
  rw [← AddMonoidHom.mem_ker, h]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨f, rfl⟩ := (unitsEquiv X.functionField).symm.surjective b
    exact ⟨f.toMul, hb⟩
  exact fun ⟨f, hf⟩ => ⟨_, hf⟩

end HigherDimensionalClassFieldTheory.KatoSaito
