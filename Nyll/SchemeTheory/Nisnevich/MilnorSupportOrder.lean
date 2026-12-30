/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportEtaleStalk
public import Nyll.SchemeTheory.Nisnevich.MilnorTameLow
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! # Tame residue in weight one and order of vanishing -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.DVR

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)]

/-- A uniformizer in the first slot has positive order in both conventions. -/
theorem intEquiv_stalkResidue (a : K X.functionField 1) :
    intEquiv (X.residueField x) (stalkResidue x 0 a) =
      X.ord ((unitsEquiv X.functionField a).toMul : X.functionField) x := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk x)
  refine (intEquiv_tameResidue X.functionField hπ a).trans ?_
  let b := (unitsEquiv X.functionField a).toMul
  let u := unitPart X.functionField hπ b
  let n := DVR.ord X.functionField hπ b
  have he : algebraMap (X.presheaf.stalk x) X.functionField (u : X.presheaf.stalk x) *
      algebraMap (X.presheaf.stalk x) X.functionField π ^ n = (b : X.functionField) := by
    have h := congrArg Units.val (unitPart_mul_pow X.functionField hπ b)
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val] at h
    exact h
  change n = X.ord (b : X.functionField) x
  rw [← he, Scheme.ord_mul (algebraMap_functionField_ne_zero u.ne_zero)
    (zpow_ne_zero _ (algebraMap_functionField_ne_zero hπ.ne_zero)),
    Scheme.ord_algebraMap_eq_zero_of_isUnit u.isUnit,
    Scheme.ord_zpow_algebraMap_irreducible hπ, zero_add]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
