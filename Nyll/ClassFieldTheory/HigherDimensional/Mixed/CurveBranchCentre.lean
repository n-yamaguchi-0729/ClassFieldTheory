/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveBranchSymbol

/-! # Restricting an ambient congruence class to the branches at one point -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport

attribute [local instance] isIntegral_integralComponentAt

variable {X Y : Scheme.{u}} [JacobsonSpace X] [IsIntegral Y] {U : X.Opens}
    (c : PointOne X) (hc : coheight c.val = 1) (I : Modulus U)
    (f : Y ⟶ (integralComponentAt c.val).subscheme) [IsFinite f] (hb : IsBirational f)

local notation "j" => Scheme.IdealSheafData.subschemeι (integralComponentAt c.val)
local notation "π" => f ≫ (j)
local notation "D" => curveBranchDiagonal c I f
local notation "E" => normalizedCurveFunction c f hb

/-- The ambient closed point beneath a branch. -/
def curveBranchCentre (t : CurveBranches c f U) : CurveBoundary U c :=
  ⟨(π).onClosedPoints t.val, t.property,
    specializes_iff_mem_closure.mpr (f t.val.val).property⟩

omit [IsIntegral Y] in
theorem curveBranchCentre_eq_iff (t : CurveBranches c f U) (x : CurveBoundary U c) :
    curveBranchCentre c f t = x ↔ (π) t.val.val = x.val.val :=
  ⟨fun h => congrArg (fun a : CurveBoundary U c => a.val.val) h,
    fun h => Subtype.ext (Subtype.ext h)⟩

theorem curveBranchDiagonal_eq_zero_of_unit (t : CurveBranches c f U)
    (a : K (X.residueField c.val) 1)
    (h : a ∈ curveBranchUnits c hc I (curveBranchCentre c f t)) : (D) ((E) a) t = 0 := by
  rw [curveBranchDiagonal_eq_zero_iff]
  apply normalizedCurveFunction_mem_principal
  let w : Branch ((π) t.val.val) :=
    ⟨c.val, specializes_iff_mem_closure.mpr (f t.val.val).property, hc⟩
  exact (unitOfPrime_mem_branchPrincipal_iff I.val w w.prime w.point_prime a).mp h

variable {a b : K (X.residueField c.val) 1} {x : CurveBoundary U c}
    (h : curveBoundaryDiagonal c hc I b = curveBoundarySingle c hc I x a)

include h in
theorem curveBranchDiagonal_eq_at_centre (t : CurveBranches c f U)
    (he : (π) t.val.val = x.val.val) : (D) ((E) b) t = (D) ((E) a) t := by
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub, ← map_sub]
  apply curveBranchDiagonal_eq_zero_of_unit c hc I f hb
  rw [(curveBranchCentre_eq_iff c f t x).mpr he]
  apply QuotientAddGroup.eq_iff_sub_mem.mp
  exact (congrFun h x).trans (curveBoundarySingle_same c hc I x a)

include h in
theorem curveBranchDiagonal_eq_off_centre (t : CurveBranches c f U)
    (he : (π) t.val.val ≠ x.val.val) : (D) ((E) b) t = 0 := by
  apply curveBranchDiagonal_eq_zero_of_unit c hc I f hb
  apply (QuotientAddGroup.eq_zero_iff _).mp
  exact (congrFun h _).trans
    (curveBoundarySingle_other c hc I (mt (curveBranchCentre_eq_iff c f t x).mp he) a)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
