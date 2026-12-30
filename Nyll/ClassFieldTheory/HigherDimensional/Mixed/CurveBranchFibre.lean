/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveBranchCentre

/-! # A congruence concentrated on the fibre of the normalization -/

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

/-- Closed points of the normalization over one ambient closed point. -/
abbrev CurveBranchesAbove (x : closedPoints X) :=
  {t : closedPoints Y // (π) t.val = x.val}

omit [JacobsonSpace X] [IsIntegral Y] in
theorem curveBranchesAbove_finite (x : closedPoints X) :
    Finite (CurveBranchesAbove c f x) := by
  have := ((π).finite_preimage_singleton x.val).to_subtype
  exact Finite.of_injective
    (fun t : CurveBranchesAbove c f x => (⟨t.val.val, t.property⟩ : (π) ⁻¹' {x.val}))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : (π) ⁻¹' {x.val} => t.val) h)))

omit [JacobsonSpace X] [IsIntegral Y] [IsFinite f] in
theorem curveBranchAbove_outside (x : closedPoints X) (hx : x.val ∉ U)
    (t : CurveBranchesAbove c f x) : (π) t.val.val ∉ U := t.property.symm ▸ hx

/-- A point above a boundary point is a branch on the boundary. -/
def asCurveBranch (x : CurveBoundary U c) (t : CurveBranchesAbove c f x.val) :
    CurveBranches c f U := ⟨t.val, curveBranchAbove_outside c f x.val x.property.1 t⟩

theorem sum_curveBranchSingle (x : CurveBoundary U c)
    [Fintype (CurveBranchesAbove c f x.val)]
    {a b : K (X.residueField c.val) 1}
    (h : curveBoundaryDiagonal c hc I b = curveBoundarySingle c hc I x a) :
    ∑ t : CurveBranchesAbove c f x.val,
      curveBranchSingle c I f (asCurveBranch c f x t) ((E) a) = (D) ((E) b) := by
  classical
  funext s
  rw [Finset.sum_apply]
  by_cases he : (π) s.val.val = x.val.val
  · let t : CurveBranchesAbove c f x.val := ⟨s.val, he⟩
    have ht : asCurveBranch c f x t = s := Subtype.ext rfl
    rw [Finset.sum_eq_single t, ht, curveBranchSingle_same,
      curveBranchDiagonal_eq_at_centre c hc I f hb h s he]
    · intro u _ hu
      refine curveBranchSingle_other c I f ?_ _
      exact fun e => hu (Subtype.ext (congrArg (fun t : CurveBranches c f U => t.val) e.symm))
    · exact fun hn => (hn (Finset.mem_univ t)).elim
  rw [curveBranchDiagonal_eq_off_centre c hc I f hb h s he]
  refine Finset.sum_eq_zero fun t _ => curveBranchSingle_other c I f ?_ _
  intro e
  exact he ((congrArg (fun y : CurveBranches c f U => (π) y.val.val) e).trans t.property)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
