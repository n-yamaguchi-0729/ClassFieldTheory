/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersChangeCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveBranchSymbol

/-! # Change of modulus on the branches of a finite normalization -/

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

attribute [local instance] isIntegral_integralComponentAt

variable [IsIntegral Y] (f : Y ⟶ (integralComponentAt c.val).subscheme)

local notation "π" => f ≫ Scheme.IdealSheafData.subschemeι (integralComponentAt c.val)

section Diagonal

omit [AlgebraicGeometry.IsNoetherian X] [JacobsonSpace X]
include h

theorem curveBranchDiagonal_change (a : Additive Y.functionFieldˣ) (z : CurveBranches c f U)
    (ha : curveBranchDiagonal c I f a z = 0) : curveBranchDiagonal c J f a z = 0 := by
  rw [curveBranchDiagonal_eq_zero_iff] at ha ⊢
  exact DVR.principal_mono _ (Scheme.IdealSheafData.stalkIdeal_mono
    (Scheme.IdealSheafData.comap_mono (π) h) _) ha

theorem curveBranchSingle_change (z : CurveBranches c f U) {a b : Additive Y.functionFieldˣ}
    (hb : curveBranchDiagonal c I f b = curveBranchSingle c I f z a) :
    curveBranchDiagonal c J f b = curveBranchSingle c J f z a := by
  funext y
  by_cases he : y = z
  · subst y
    rw [curveBranchSingle_same, ← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
    apply curveBranchDiagonal_change h
    rw [map_sub, Pi.sub_apply, hb, curveBranchSingle_same, sub_self]
  rw [curveBranchSingle_other c J f he]
  exact curveBranchDiagonal_change h c f b y
    ((congrFun hb y).trans (curveBranchSingle_other c I f he a))

end Diagonal

variable [IsFinite f] [IsNormal Y] (hb : IsBirational f)

theorem modulusTransition_curveBranchSymbol (z : closedPoints Y)
    (hz : (f ≫ (integralComponentAt c.val).subschemeι) z.val ∉ U)
    (a : Additive Y.functionFieldˣ) :
    (t) (curveBranchSymbol q p c hu I f hb z hz a) =
      curveBranchSymbol q p c hu J f hb z hz a := by
  let s : CurveBranches c f U := ⟨z, hz⟩
  obtain ⟨b, he⟩ := curveBranchDiagonal_surjective c hu I f hb q (curveBranchSingle c I f s a)
  rw [curveBranchSymbol_apply, curveBranchSymbol_apply, ← he,
    ← curveBranchSingle_change h c f s he,
    curveNormalizationClass_diagonal, curveNormalizationClass_diagonal, map_neg,
    modulusTransition_curvePrincipalClass]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
