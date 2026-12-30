/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveNormalizationRelations

/-! # Simultaneous reduction to the branches of a normalized curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport

attribute [local instance] isIntegral_integralComponentAt

variable {X Y : Scheme.{u}} [IsIntegral Y] {U : X.Opens}
    (c : PointOne X) (hu : c.val ∈ U) (I : Modulus U)
    (f : Y ⟶ (integralComponentAt c.val).subscheme) (hb : IsBirational f)

local notation "Z" => integralComponentAt c.val
local notation "j" => Scheme.IdealSheafData.subschemeι (integralComponentAt c.val)
local notation "π" => f ≫ (j)

/-- All branches on the chosen normalization lying above omitted points. -/
abbrev CurveBranches (U : X.Opens) :=
  {t : closedPoints Y // (π) t.val ∉ U}

/-- Congruence quotients at the omitted points of the normalization. -/
abbrev CurveBranchTerms :=
  ∀ t : CurveBranches c f U, K Y.functionField 1 ⧸
    stalkCongruence (I.val.comap (π)) t.val.val 1

/-- Record a rational function in the congruence quotient at each branch. -/
def curveBranchDiagonal : Additive Y.functionFieldˣ →+ CurveBranchTerms c I f :=
  (DVR.diagonal (fun t : CurveBranches c f U => Y.presheaf.stalk t.val.val)
    Y.functionField (fun t => (I.val.comap (π)).stalkIdeal t.val.val) 1).comp
      (unitsEquiv Y.functionField).symm.toAddMonoidHom

theorem curveBranchDiagonal_apply (a : Additive Y.functionFieldˣ) (t : CurveBranches c f U) :
    curveBranchDiagonal c I f a t =
      QuotientAddGroup.mk' (stalkCongruence (I.val.comap (π)) t.val.val 1)
        ((unitsEquiv Y.functionField).symm a) := rfl

theorem curveBranchDiagonal_eq_zero_iff (a : Additive Y.functionFieldˣ)
    (t : CurveBranches c f U) :
    curveBranchDiagonal c I f a t = 0 ↔ a.toMul ∈
      DVR.principal Y.functionField ((I.val.comap (π)).stalkIdeal t.val.val) := by
  change QuotientAddGroup.mk ((unitsEquiv Y.functionField).symm a) =
    (0 : K Y.functionField 1 ⧸ stalkCongruence (I.val.comap (π)) t.val.val 1) ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  rw [stalkCongruence, mem_fractionCongruence_one_iff, AddEquiv.apply_symm_apply]

variable [IsNoetherian X] [IsFinite f]

include hb hu in
theorem curveBranches_finite : Finite (CurveBranches c f U) := by
  have := LocallyOfFiniteType.isNoetherian (π)
  have hd := height_genericPoint_finite_birational
    ((height_genericPoint_integralComponent c.val).trans c.property) f hb
  let J := (boundaryPower U 0).val.comap (π)
  have hj : genericPoint Y ∉ J.support := by
    rw [show J = (boundaryPower U 0).val.comap (π) from rfl,
      Scheme.IdealSheafData.support_comap]
    exact (isModulus_iff U _).mp (boundaryPower U 0).property _
      (normalizedCurve_generic_mem c hu f hb)
  have := boundary_finite hd J hj
  have ht (t : CurveBranches c f U) : t.val.val ∈ J.support := by
    rw [show J = (boundaryPower U 0).val.comap (π) from rfl,
      Scheme.IdealSheafData.support_comap]
    exact t.property
  exact Finite.of_injective (fun t => (⟨t.val, ht t⟩ : Boundary J))
    (fun _ _ he => Subtype.ext (congrArg (fun z : Boundary J => z.val) he))

variable [IsNormal Y] (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]

include hb hu q in
theorem curveBranchDiagonal_surjective : Function.Surjective (curveBranchDiagonal c I f) := by
  have := LocallyOfFiniteType.isNoetherian (π)
  have : Y.IsSeparated := ⟨by rw [← Limits.terminal.comp_from ((π) ≫ q)]; infer_instance⟩
  have hd := height_genericPoint_finite_birational
    ((height_genericPoint_integralComponent c.val).trans c.property) f hb
  have hi : genericPoint Y ∉ (I.val.comap (π)).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact (isModulus_iff U _).mp I.property _ (normalizedCurve_generic_mem c hu f hb)
  have := curveBranches_finite c hu f hb
  exact (curveDiagonal_surjective hd (fun t : CurveBranches c f U => t.val)
    Subtype.val_injective (fun t => (I.val.comap (π)).stalkIdeal t.val.val)
    (fun t => stalkIdeal_ne_bot_of_generic _ hi t.val.val) 0).comp
      (unitsEquiv Y.functionField).symm.surjective

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
