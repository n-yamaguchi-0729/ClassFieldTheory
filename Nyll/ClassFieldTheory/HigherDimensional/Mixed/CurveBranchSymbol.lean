/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveNormalizationClass

/-! # The contribution of an individual branch on the normalization -/

@[expose] public section

noncomputable section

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
    (c : PointOne X) (hu : c.val ∈ U) (I : Modulus U)
    (f : Y ⟶ (integralComponentAt c.val).subscheme) [IsFinite f] (hb : IsBirational f)

local notation "Z" => integralComponentAt c.val
local notation "j" => Scheme.IdealSheafData.subschemeι (integralComponentAt c.val)
local notation "π" => f ≫ (j)
local notation "M" => modulusSystem q p
local notation "D" => curveBranchDiagonal c I f
local notation "E" => normalizedCurveFunction c f hb

section Single

omit [AlgebraicGeometry.IsNoetherian X] [JacobsonSpace X] [IsNormal Y] [IsFinite f]

/-- Put a single value into its component on the normalization. -/
def curveBranchSingle (t : CurveBranches c f U) :
    Additive Y.functionFieldˣ →+ CurveBranchTerms c I f := by
  classical
  exact { toFun := fun a => Pi.single t ((D) a t)
          map_zero' := by rw [map_zero, Pi.zero_apply, Pi.single_zero]
          map_add' := fun a b => by rw [map_add, Pi.add_apply, Pi.single_add] }

local notation "B" => fun t : CurveBranches c f U => K Y.functionField 1 ⧸
  stalkCongruence (I.val.comap (π)) t.val.val 1

theorem curveBranchSingle_same (t : CurveBranches c f U) (a : Additive Y.functionFieldˣ) :
    curveBranchSingle c I f t a t = (D) a t := by
  classical
  exact Pi.single_eq_same («M» := (B)) t ((D) a t)

theorem curveBranchSingle_other {t s : CurveBranches c f U} (h : s ≠ t)
    (a : Additive Y.functionFieldˣ) :
    curveBranchSingle c I f t a s = 0 := by
  classical
  exact Pi.single_eq_of_ne («M» := (B)) h ((D) a t)

theorem curveBranchSingle_eq_zero (t : CurveBranches c f U) (a : Additive Y.functionFieldˣ)
    (ha : a.toMul ∈ DVR.principal Y.functionField ((I.val.comap (π)).stalkIdeal t.val.val)) :
    curveBranchSingle c I f t a = 0 := by
  funext s
  by_cases h : s = t
  · subst s
    rw [curveBranchSingle_same]
    exact (curveBranchDiagonal_eq_zero_iff c I f a t).mpr ha
  exact curveBranchSingle_other c I f h a

end Single

variable (t : closedPoints Y) (ht : (f ≫ (integralComponentAt c.val).subschemeι) t.val ∉ U)

/-- Local symbol on one branch of a normalized curve. -/
def curveBranchSymbol :
    Additive Y.functionFieldˣ →+ (M).X (OrderDual.toDual I) :=
  -((curveNormalizationClass q p c hu I f hb).comp (curveBranchSingle c I f ⟨t, ht⟩))

theorem curveBranchSymbol_apply (a : Additive Y.functionFieldˣ) :
    curveBranchSymbol q p c hu I f hb t ht a =
      -curveNormalizationClass q p c hu I f hb (curveBranchSingle c I f ⟨t, ht⟩ a) := rfl

theorem curveBranchSymbol_eq_zero (a : Additive Y.functionFieldˣ)
    (ha : a.toMul ∈ DVR.principal Y.functionField ((I.val.comap (π)).stalkIdeal t.val)) :
    curveBranchSymbol q p c hu I f hb t ht a = 0 := by
  rw [curveBranchSymbol_apply, curveBranchSingle_eq_zero c I f ⟨t, ht⟩ a ha,
    map_zero, neg_zero]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
