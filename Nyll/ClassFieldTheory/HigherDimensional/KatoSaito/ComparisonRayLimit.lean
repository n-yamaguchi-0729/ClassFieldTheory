/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ComparisonLimit

/-! # Passing between Kato–Saito and the classical ray class limit -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory IsDedekindDomain ProCGroups.InverseSystems
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.KatoSaito

open Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open RayClass

variable (U : (Spec (CommRingCat.of (𝓞 K))).Opens)

local notation "P" => places K (U : Set (Spec (CommRingCat.of (𝓞 K))))
local notation "BI" => BoundaryIdeal K P

variable (hU : (U : Set (Spec (CommRingCat.of (𝓞 K)))).Nonempty)

local notation "S" => integerClassSystem K U hU 1
local notation "M" => modulusSystem K P
local notation "R" => raySystem K P
local notation "D" => Additive (InverseSystem.inverseLimit (modulusSystem K P))

attribute [local instance] instAddCommGroupAddInverseLimit

/-- Classical ray class coordinates on a Kato–Saito class. -/
def rayLimitCohomologyEquiv : classGroup U 1 ≃ₜ+ Additive (R).inverseLimit :=
  let e := modulusRayLimitEquiv K P
  (arithmeticLimitEquiv K U hU).symm.trans
    ⟨e.toMulEquiv.toAdditive, e.continuous, e.symm.continuous⟩

theorem projection_rayLimitCohomologyEquiv (I : BI) (x : classGroup U 1) :
    (R).projection (OrderDual.toDual I) (rayLimitCohomologyEquiv K U hU x).toMul =
      ((rayCohomologyEquiv K I.val I.property.1).symm
        (projection U 1 (boundaryIdealOrderIso K U hU I) x)).toMul := by
  change (R).projection _ (modulusRayLimitEquiv K P
    ((arithmeticLimitEquiv K U hU).symm x).toMul) = _
  rw [projection_modulusRayLimitEquiv, projection_arithmeticLimitEquiv_symm]
  rfl

theorem projection_rayLimitCohomologyEquiv_symm (I : BI) (x : Additive (R).inverseLimit) :
    projection U 1 (boundaryIdealOrderIso K U hU I) ((rayLimitCohomologyEquiv K U hU).symm x) =
      rayCohomologyEquiv K I.val I.property.1
        (Additive.ofMul ((R).projection (OrderDual.toDual I) x.toMul)) := by
  have he := projection_rayLimitCohomologyEquiv K U hU I ((rayLimitCohomologyEquiv K U hU).symm x)
  rw [ContinuousAddEquiv.apply_symm_apply] at he
  exact (rayCohomologyEquiv K I.val I.property.1).symm_apply_eq.mp
    (congrArg Additive.ofMul he.symm)

end HigherDimensionalClassFieldTheory.KatoSaito
