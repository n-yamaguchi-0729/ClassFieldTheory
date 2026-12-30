/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveBranchFibre

/-! # Decomposition of the local symbol into normalized branch symbols

Relative to the same ambient ideal, the symbol at a possibly singular
point is the sum over all branches above it. In particular it vanishes
when the rational function lies in the prescribed principal subgroup
on every one of these branches. -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport CurveRestriction

attribute [local instance] isIntegral_integralComponentAt open_cycle_jacobson normalized_jacobson

variable {X Y : Scheme.{u}} [IsIntegral Y] [IsNormal Y] {U : X.Opens}
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    [IsNoetherian X] [JacobsonSpace X]
    (c : PointOne X) (hu : c.val ∈ U) (hc : coheight c.val = 1) (I : Modulus U)
    (f : Y ⟶ (integralComponentAt c.val).subscheme) [IsFinite f] (hb : IsBirational f)

local notation "Z" => integralComponentAt c.val
local notation "j" => Scheme.IdealSheafData.subschemeι (integralComponentAt c.val)
local notation "π" => f ≫ (j)
local notation "M" => modulusSystem q p
local notation "D" => curveBranchDiagonal c I f
local notation "E" => normalizedCurveFunction c f hb

variable (x : closedPoints X) (hx : x.val ∉ U) (hs : c.val ⤳ x.val)

theorem finsum_curveBranchSymbol (a : K (X.residueField c.val) 1) :
    (∑ᶠ t : CurveBranchesAbove c f x, curveBranchSymbol q p c hu I f hb t.val
      (curveBranchAbove_outside c f x hx t) ((E) a)) =
        curveLocalSymbol q p c hu hc I x hx hs a := by
  have := curveBranchesAbove_finite c f x
  let := Fintype.ofFinite (CurveBranchesAbove c f x)
  let z : CurveBoundary U c := ⟨x, hx, hs⟩
  obtain ⟨b, h⟩ := curveBoundaryDiagonal_surjective c hu hc I q (curveBoundarySingle c hc I z a)
  rw [finsum_eq_sum_of_fintype]
  simp only [curveBranchSymbol_apply]
  rw [Finset.sum_neg_distrib, ← map_sum, curveLocalSymbol_apply]
  change -curveNormalizationClass q p c hu I f hb
    (∑ t : CurveBranchesAbove c f x, curveBranchSingle c I f (asCurveBranch c f z t) ((E) a)) =
    -curveBoundaryClass q p c hu hc I (curveBoundarySingle c hc I z a)
  rw [sum_curveBranchSingle c hc I f hb z h, ← h, curveNormalizationClass_function,
    curveBoundaryClass_diagonal]

theorem curveLocalSymbol_eq_zero_of_normalization (a : K (X.residueField c.val) 1)
    (ha : ∀ t : closedPoints Y, (π) t.val = x.val →
      ((E) a).toMul ∈ DVR.principal Y.functionField
        ((I.val.comap (π)).stalkIdeal t.val)) :
    curveLocalSymbol q p c hu hc I x hx hs a = 0 := by
  rw [← finsum_curveBranchSymbol q p c hu hc I f hb x hx hs a]
  exact finsum_eq_zero_of_forall_eq_zero fun t =>
    curveBranchSymbol_eq_zero q p c hu I f hb t.val _ _ (ha t.val t.property)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
