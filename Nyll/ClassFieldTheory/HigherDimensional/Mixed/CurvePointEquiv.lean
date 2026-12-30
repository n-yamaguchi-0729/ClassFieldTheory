/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveExtensionCycle

/-! # Integral closed curves in the open and ambient dimension-one points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport CurveRestriction

attribute [local instance] isIntegral_integralComponentAt open_cycle_jacobson normalized_jacobson

variable {X : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local notation "r" C:max => CurveRestriction.ofFinite q (ClosedCurve.inclusion C)
  (ClosedCurve.model C)

theorem height_one_in_open [JacobsonSpace X] (c : PointOne X) (hc : c.val ∈ U) :
    height (α := U.toScheme) ⟨c.val, hc⟩ = 1 := by
  have hle {a b : U.toScheme} : U.ι a ≤ U.ι b ↔ a ≤ b :=
    U.ι.isOpenEmbedding.isInducing.specializes_iff
  have hm : StrictMono U.ι := by
    intro a b
    simp only [lt_iff_le_not_ge, hle, imp_self]
  refine le_antisymm
    ((height_le_height_apply_of_strictMono U.ι hm _).trans c.property.le)
    (Order.one_le_iff_ne_zero.mpr fun h => ?_)
  exact c.not_isClosed (U.ι.closedPoints_subset_preimage_closedPoints
    (mem_closedPoints_iff.mpr (isClosed_of_height_zero h)))

/-- Restrict a dimension-one point to the ambient open, then take its
reduced closure there. -/
def closedCurveOfPoint [JacobsonSpace X] (c : PointOne X) (hc : c.val ∈ U) : ClosedCurve p :=
  let z : PointOne U.toScheme := ⟨⟨c.val, hc⟩, height_one_in_open c hc⟩
  ⟨integralComponentAt z.val, inferInstance, pointOne_dimension z, inferInstance⟩

theorem curvePoint_closedCurveOfPoint [JacobsonSpace X] (c : PointOne X) (hc : c.val ∈ U) :
    CurveRestriction.curvePoint q (closedCurveOfPoint p c hc)
      (r (closedCurveOfPoint p c hc)) = c := by
  apply Subtype.ext
  rw [curvePoint_val]
  nyll_kernel_exact congrArg U.ι
    (genericPointOf_integralComponentAt (⟨c.val, hc⟩ : U.toScheme))

theorem closedCurveOfPoint_curvePoint [JacobsonSpace X] (C : ClosedCurve p) :
    closedCurveOfPoint p (CurveRestriction.curvePoint q C (r C))
      (curvePoint_mem q C (r C)) = C := by
  apply Subtype.ext
  exact integralComponentAt_genericPointOf C.ideal inferInstance

/-- Curves indexed by their generic point in the compactification. -/
def curvePointEquiv [JacobsonSpace X] :
    ClosedCurve p ≃ {c : PointOne X // c.val ∈ U} where
  toFun C := ⟨CurveRestriction.curvePoint q C (r C), curvePoint_mem q C (r C)⟩
  invFun c := closedCurveOfPoint p c.val c.property
  left_inv := closedCurveOfPoint_curvePoint q p
  right_inv c := Subtype.ext (curvePoint_closedCurveOfPoint q p c.val c.property)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
