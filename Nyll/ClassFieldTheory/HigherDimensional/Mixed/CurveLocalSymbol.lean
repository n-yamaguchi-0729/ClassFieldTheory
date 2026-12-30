/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveBoundaryClass

/-! # Local symbols in the ambient modulus quotient

The local term uses the negative of the restricted principal class.
With this convention the sum over the omitted points cancels the
class of the principal cycle on the open. -/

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

open RingMilnor.Surface

variable [IsNoetherian X] [JacobsonSpace X] (c : PointOne X) (hu : c.val ∈ U)
    (hc : coheight c.val = 1) (I : Modulus U)

local notation "M" => (modulusSystem q p)
local notation "Q" => (modulusFamily q p)
local notation "D" => curveBoundaryDiagonal c hc I

section Single

omit [AlgebraicGeometry.IsNoetherian X] [JacobsonSpace X]

/-- Put the congruence class of a function into just one component. -/
def curveBoundarySingle (x : CurveBoundary U c) :
    K (X.residueField c.val) 1 →+ CurveBoundaryTerms c hc I := by
  classical
  exact { toFun := fun a => Pi.single x ((D) a x)
          map_zero' := by rw [map_zero, Pi.zero_apply, Pi.single_zero]
          map_add' := fun a b => by rw [map_add, Pi.add_apply, Pi.single_add] }

theorem curveBoundarySingle_same (x : CurveBoundary U c) (a : K (X.residueField c.val) 1) :
    curveBoundarySingle c hc I x a x = (D) a x := by
  classical
  exact Pi.single_eq_same («M» := fun y => K (X.residueField c.val) 1 ⧸ curveBranchUnits c hc I y)
    x ((D) a x)

theorem curveBoundarySingle_other {x y : CurveBoundary U c} (h : y ≠ x)
    (a : K (X.residueField c.val) 1) :
    curveBoundarySingle c hc I x a y = 0 := by
  classical
  exact Pi.single_eq_of_ne («M» := fun y => K (X.residueField c.val) 1 ⧸ curveBranchUnits c hc I y)
    h ((D) a x)

theorem curveBoundarySingle_eq_zero_iff (x : CurveBoundary U c)
    (a : K (X.residueField c.val) 1) :
    curveBoundarySingle c hc I x a = 0 ↔ a ∈ curveBranchUnits c hc I x := by
  constructor
  · intro h
    apply (QuotientAddGroup.eq_zero_iff _).mp
    exact (curveBoundarySingle_same c hc I x a).symm.trans (congrFun h x)
  intro h
  funext y
  by_cases he : y = x
  · subst y
    rw [curveBoundarySingle_same]
    exact (QuotientAddGroup.eq_zero_iff _).mpr h
  exact curveBoundarySingle_other c hc I he a

theorem sum_curveBoundarySingle [Fintype (CurveBoundary U c)]
    (a : K (X.residueField c.val) 1) :
    ∑ x : CurveBoundary U c, curveBoundarySingle c hc I x a = (D) a := by
  classical
  exact Finset.univ_sum_single ((D) a)

end Single

variable (x : closedPoints X) (hx : x.val ∉ U) (hs : c.val ⤳ x.val)

/-- The contribution of one omitted point on a curve to the modulus quotient. -/
def curveLocalSymbol :
    K (X.residueField c.val) 1 →+ (M).X (OrderDual.toDual I) :=
  -((curveBoundaryClass q p c hu hc I).comp (curveBoundarySingle c hc I ⟨x, hx, hs⟩))

theorem curveLocalSymbol_apply (a : K (X.residueField c.val) 1) :
    curveLocalSymbol q p c hu hc I x hx hs a =
      -(curveBoundaryClass q p c hu hc I (curveBoundarySingle c hc I ⟨x, hx, hs⟩ a)) := rfl

theorem curveLocalSymbol_eq_zero (a : K (X.residueField c.val) 1)
    (ha : let t : Branch x.val := ⟨c.val, hs, hc⟩
          t.unitOfPrime t.prime t.point_prime a ∈
            branchPrincipal (I.val.stalkIdeal x.val) t.prime) :
    curveLocalSymbol q p c hu hc I x hx hs a = 0 := by
  rw [curveLocalSymbol_apply, (curveBoundarySingle_eq_zero_iff c hc I ⟨x, hx, hs⟩ a).mpr ha,
    map_zero, neg_zero]

theorem finsum_curveLocalSymbol (a : K (X.residueField c.val) 1) :
    (∑ᶠ z : CurveBoundary U c, curveLocalSymbol q p c hu hc I z.val z.property.1 z.property.2 a) =
      -((Q).map (OrderDual.toDual I)
        (restrictCycle U (curvePrincipalCycle c (curveFunction c.val a)))) := by
  have := curveBoundary_finite c hu
  let := Fintype.ofFinite (CurveBoundary U c)
  rw [finsum_eq_sum_of_fintype]
  simp only [curveLocalSymbol_apply]
  rw [Finset.sum_neg_distrib, ← map_sum, sum_curveBoundarySingle,
    curveBoundaryClass_diagonal, curvePrincipalClass_apply]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
