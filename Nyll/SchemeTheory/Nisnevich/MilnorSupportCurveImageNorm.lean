/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurveImage
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurveNorm

/-! # Norm pushforward from a curve on a finite cover to its image -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace Order Stacks.Chow RingMilnor

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f] (c : PointOne Y)

local notation "W" => integralComponentAt c.val
local notation "Z" => integralComponentAt (Subtype.val (curveImagePoint f c))

/-- Norm of a rational function from a curve to its image. -/
def curveImageNorm :
    Additive (W).subscheme.functionFieldˣ →+ Additive (Z).subscheme.functionFieldˣ :=
  (denseFieldNorm (curveImageMap f c) (curveImageMap_dense f c)).toAdditive

variable [IsNoetherian X] [JacobsonSpace X] [IsNoetherian Y] [JacobsonSpace Y]

theorem push_curvePrincipalCycle (a : Additive (W).subscheme.functionFieldˣ) :
    ZeroCycle.push f (curvePrincipalCycle c a) =
      curvePrincipalCycle (curveImagePoint f c) (curveImageNorm f c a) := by
  let _ : CompactSpace (W).subscheme := QuasiCompact.compactSpace_of_compactSpace (W).subschemeι
  let _ : CompactSpace (Z).subscheme := QuasiCompact.compactSpace_of_compactSpace (Z).subschemeι
  have : IsNoetherian (W).subscheme := {}
  have : IsNoetherian (Z).subscheme := {}
  have := LocallyOfFiniteType.jacobsonSpace (Z).subschemeι
  have hc := (height_genericPoint_integralComponent c.val).trans c.property
  have hd := (height_genericPoint_integralComponent (curveImagePoint f c).val).trans
    (curveImagePoint f c).property
  change ZeroCycle.push f (ZeroCycle.push (W).subschemeι
    (milnorOrderCycle _ ((unitsEquiv _).symm a))) = _
  rw [← AddMonoidHom.comp_apply (ZeroCycle.push f), ← ZeroCycle.push_comp]
  simp only [← curveImageMap_subschemeι f c, ZeroCycle.push_comp (curveImageMap f c),
    AddMonoidHom.comp_apply,
    push_milnorOrderCycle_norm hd hc _ (curveImageMap_dense f c)]
  rfl

attribute [local instance] open_cycle_jacobson

theorem push_restrict_curvePrincipalCycle (U : X.Opens)
    (a : Additive (W).subscheme.functionFieldˣ) :
    ZeroCycle.push (f ∣_ U) (restrictCycle (f ⁻¹ᵁ U) (curvePrincipalCycle c a)) =
      restrictCycle U (curvePrincipalCycle (curveImagePoint f c) (curveImageNorm f c a)) := by
  rw [← restrictCycle_push, push_curvePrincipalCycle]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
