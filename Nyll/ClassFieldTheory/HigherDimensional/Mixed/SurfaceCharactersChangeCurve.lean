/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersChange
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveLocalSymbol

/-! # Changing the common modulus of the curve symbols -/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich
open ProCGroups.Abelian ProCGroups.InverseSystems

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport CurveRestriction

attribute [local instance] open_cycle_jacobson instAddCommGroupAddInverseLimit
attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

variable {X Y : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local notation "M" => (modulusSystem q p)
local notation "Q" => (modulusFamily q p)

variable [IsNoetherian X] [JacobsonSpace X] {I J : Modulus U} (h : I ≤ J)
    (c : PointOne X) (hu : c.val ∈ U) (hc : coheight c.val = 1)

local notation "t" => modulusTransition q p h

theorem modulusTransition_curvePrincipalClass (a : K (X.residueField c.val) 1) :
    (t) (curvePrincipalClass q p c I a) = curvePrincipalClass q p c J a :=
  modulusTransition_cycle q p h _

section Diagonal

omit [AlgebraicGeometry.IsNoetherian X] [JacobsonSpace X]

theorem curveBranchUnits_mono (x : CurveBoundary U c) :
    Monotone fun L : Modulus U => curveBranchUnits c hc L x := by
  intro A B hab a ha
  let w : Branch x.val.val := ⟨c.val, x.property.2, hc⟩
  exact branchPrincipal_mono x.val w hab ha

include h in
theorem curveBoundarySingle_change (x : CurveBoundary U c) {a b : K (X.residueField c.val) 1}
    (hb : curveBoundaryDiagonal c hc I b = curveBoundarySingle c hc I x a) :
    curveBoundaryDiagonal c hc J b = curveBoundarySingle c hc J x a := by
  funext y
  by_cases he : y = x
  · subst y
    rw [curveBoundarySingle_same]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    apply curveBranchUnits_mono c hc x h
    exact QuotientAddGroup.eq_iff_sub_mem.mp
      ((congrFun hb x).trans (curveBoundarySingle_same c hc I x a))
  rw [curveBoundarySingle_other c hc J he]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  apply curveBranchUnits_mono c hc y h
  exact (QuotientAddGroup.eq_zero_iff _).mp
    ((congrFun hb y).trans (curveBoundarySingle_other c hc I he a))

end Diagonal

theorem modulusTransition_curveLocalSymbol (x : closedPoints X) (hx : x.val ∉ U)
    (hs : c.val ⤳ x.val) (a : K (X.residueField c.val) 1) :
    (t) (curveLocalSymbol q p c hu hc I x hx hs a) =
      curveLocalSymbol q p c hu hc J x hx hs a := by
  let z : CurveBoundary U c := ⟨x, hx, hs⟩
  obtain ⟨b, hb⟩ := curveBoundaryDiagonal_surjective c hu hc I q (curveBoundarySingle c hc I z a)
  rw [curveLocalSymbol_apply, curveLocalSymbol_apply, ← hb,
    ← curveBoundarySingle_change h c hc z hb, curveBoundaryClass_diagonal,
    curveBoundaryClass_diagonal, map_neg, modulusTransition_curvePrincipalClass]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
