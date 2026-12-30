/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveRestrictionRelations
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveBranchApproximation

/-! # Ambient relations detected in the branch fields -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport CurveRestriction

attribute [local instance] isIntegral_integralComponentAt open_cycle_jacobson normalized_jacobson

variable {X : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

open RingMilnor.Surface

variable [IsNoetherian X] [JacobsonSpace X] (c : PointOne X) (hu : c.val ∈ U)
    (hc : coheight c.val = 1) (I : Modulus U)

local notation "Z" => integralComponentAt c.val

include hu in
theorem curvePrincipalCycle_mem_modulusRelations_of_branch (b : K (X.residueField c.val) 1)
    (h : ∀ (x : closedPoints X) (_ : x.val ∉ U) (hs : c.val ⤳ x.val),
       let t : Branch x.val := ⟨c.val, hs, hc⟩
       t.unitOfPrime t.prime t.point_prime b ∈ branchPrincipal (I.val.stalkIdeal x.val) t.prime) :
    restrictCycle U (curvePrincipalCycle c (curveFunction c.val b)) ∈ modulusRelations q p I := by
  apply curvePrincipalCycle_mem_modulusRelations q p c hu I b
  intro z hz
  let x := (Z).subschemeι.onClosedPoints z
  have hs : c.val ⤳ x.val := specializes_iff_mem_closure.mpr z.val.property
  let t : Branch x.val := ⟨c.val, hs, hc⟩
  exact (unitOfPrime_mem_branchPrincipal_iff I.val t t.prime t.point_prime b).mp (h x hz hs)

omit [AlgebraicGeometry.IsNoetherian X] [JacobsonSpace X] in
theorem branchPrincipal_mono (x : closedPoints X) (t : Branch x.val) {A B : Modulus U}
    (h : A ≤ B) :
    branchPrincipal (A.val.stalkIdeal x.val) t.prime ≤
      branchPrincipal (B.val.stalkIdeal x.val) t.prime := by
  intro b hb
  exact DVR.principal_mono _
    (Ideal.map_mono (Scheme.IdealSheafData.stalkIdeal_mono h x.val)) hb

omit [AlgebraicGeometry.IsNoetherian X] [JacobsonSpace X] in
include q hu in
theorem exists_branch_approximation_outside (a : closedPoints X → K (X.residueField c.val) 1) :
    ∃ b : K (X.residueField c.val) 1,
      ∀ (x : closedPoints X) (_ : x.val ∉ U) (hs : c.val ⤳ x.val),
        let t : Branch x.val := ⟨c.val, hs, hc⟩
        t.unitOfPrime t.prime t.point_prime (b - a x) ∈
          branchPrincipal (I.val.stalkIdeal x.val) t.prime := by
  let J := joint U I (boundaryPower U 0)
  obtain ⟨b, hb⟩ := exists_branch_approximation q c hu hc J a
  refine ⟨b, fun x hx hs => ?_⟩
  have hJ : x.val ∈ J.val.support :=
    Or.inr (show x.val ∈ (boundaryPower U 0).val.support from hx)
  exact branchPrincipal_mono x ⟨c.val, hs, hc⟩ (joint_le_left U I _) (hb x hJ hs)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
