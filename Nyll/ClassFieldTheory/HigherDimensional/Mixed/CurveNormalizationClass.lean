/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveNormalizationDiagonal

/-! # The principal class modulo branch congruences -/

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

include hu in
theorem curveBranchDiagonal_ker_le :
    (D).ker ≤ ((curvePrincipalClass q p c I).comp (E).symm.toAddMonoidHom).ker := by
  intro a ha
  rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    curvePrincipalClass_apply, ← AddMonoidHom.mem_ker, modulusFamily_ker]
  refine curvePrincipalCycle_mem_modulusRelations_of_normalization q p c hu I f hb _ ?_
  intro y hy
  rw [AddEquiv.apply_symm_apply]
  exact (curveBranchDiagonal_eq_zero_iff c I f a ⟨y, hy⟩).mp
    (congrFun (AddMonoidHom.mem_ker.mp ha) ⟨y, hy⟩)

/-- The restricted principal class computed from independent branch data. -/
def curveNormalizationClass :
    CurveBranchTerms c I f →+ (M).X (OrderDual.toDual I) :=
  (D).liftOfSurjective (curveBranchDiagonal_surjective c hu I f hb q)
    ⟨(curvePrincipalClass q p c I).comp (E).symm.toAddMonoidHom,
      curveBranchDiagonal_ker_le q p c hu I f hb⟩

theorem curveNormalizationClass_diagonal (a : Additive Y.functionFieldˣ) :
    curveNormalizationClass q p c hu I f hb ((D) a) =
      curvePrincipalClass q p c I ((E).symm a) :=
  (D).liftOfRightInverse_comp_apply _ _
    ⟨(curvePrincipalClass q p c I).comp (E).symm.toAddMonoidHom,
      curveBranchDiagonal_ker_le q p c hu I f hb⟩ a

theorem curveNormalizationClass_function (b : K (X.residueField c.val) 1) :
    curveNormalizationClass q p c hu I f hb ((D) ((E) b)) = curvePrincipalClass q p c I b := by
  rw [curveNormalizationClass_diagonal, AddEquiv.symm_apply_apply]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
