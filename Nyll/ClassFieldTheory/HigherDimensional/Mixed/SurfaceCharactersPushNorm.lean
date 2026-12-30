/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersPush
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveBranchSum
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurveImageNorm
public import Nyll.SchemeTheory.Nisnevich.MilnorBranchNormSquare

/-! # The norm of a curve function on a finite cover -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport CurveRestriction

attribute [local instance] isIntegral_integralComponentAt open_cycle_jacobson normalized_jacobson

variable {X Y : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable [IsNoetherian X] [JacobsonSpace X] [IsNoetherian Y] [JacobsonSpace Y]
    (f : Y ⟶ X) [IsFinite f]
    (qY : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qY]
    (pY : (f ⁻¹ᵁ U).toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]
    (I : Modulus U)

local notation "M" => (modulusSystem q p)
local notation "Q" => (modulusFamily q p)
local notation "MY" => (modulusSystem qY pY)
local notation "QY" => (modulusFamily qY pY)
local notation "m₀" => OrderDual.toDual I
local notation "m₁" => OrderDual.toDual (pullModulus f I)

variable (c : PointOne Y) (hu : f c.val ∈ U) (hc : coheight c.val = 1)
    (hd : coheight (f c.val) = 1)

local notation "d" => curveImagePoint f c
local notation "W" => integralComponentAt c.val
local notation "Z" => integralComponentAt (f c.val)

/-- The norm to the image curve written in degree-one residue field coordinates. -/
def curveFunctionNorm :
    K (Y.residueField c.val) 1 →+ K (X.residueField (f c.val)) 1 :=
  (curveFunction (f c.val)).symm.toAddMonoidHom.comp
    ((curveImageNorm f c).comp (curveFunction c.val).toAddMonoidHom)

omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    [JacobsonSpace X] [JacobsonSpace Y] in
theorem curveFunctionNorm_apply (a : K (Y.residueField c.val) 1) :
    curveFunction (f c.val) (curveFunctionNorm f c a) =
      curveImageNorm f c (curveFunction c.val a) :=
  (curveFunction (f c.val)).apply_symm_apply _

theorem modulusPush_curvePrincipalClass (a : K (Y.residueField c.val) 1) :
    modulusPush q p f qY pY I (curvePrincipalClass qY pY c (pullModulus f I) a) =
      curvePrincipalClass q p (d) I (curveFunctionNorm f c a) := by
  rw [curvePrincipalClass_apply, curvePrincipalClass_apply, modulusPush_cycle,
    push_restrict_curvePrincipalCycle]
  exact congrArg (fun b => (Q).map (m₀) (restrictCycle U (curvePrincipalCycle (d) b)))
    (curveFunctionNorm_apply f c a).symm

variable {S T : Scheme.{u}} [IsIntegral T] [IsIntegral S]
    (i : T ⟶ (integralComponentAt (f c.val)).subscheme)
    (j : S ⟶ (integralComponentAt c.val).subscheme)
    (hi : IsBirational i) (hj : IsBirational j)
    (g : S ⟶ T) (hg : DenseRange g) (he : g ≫ i = j ≫ curveImageMap f c)

include he in
omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    [JacobsonSpace X] [JacobsonSpace Y] in
theorem normalizedCurveFunction_norm (a : K (Y.residueField c.val) 1) :
    (normalizedCurveFunction (d) i hi (curveFunctionNorm f c a)).toMul =
      denseFieldNorm g hg (normalizedCurveFunction c j hj a).toMul := by
  rw [normalizedCurveFunction_apply, normalizedCurveFunction_apply,
    denseFieldNorm_birational i j (curveImageMap f c) g he hi hj (curveImageMap_dense f c) hg]
  exact congrArg (fun b => Units.map (i.denseFieldMap hi.isDominant.denseRange).toMonoidHom
    (Additive.toMul b)) (curveFunctionNorm_apply f c a)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
