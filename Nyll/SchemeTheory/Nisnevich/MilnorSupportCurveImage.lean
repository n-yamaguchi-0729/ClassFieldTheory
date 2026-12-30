/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.CurvePrincipalCycle
public import StacksFrontier.AlgebraicGeometry.Chow.ChernCapPushforward.ComponentDegree
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension

/-! # Integral curves under a finite map -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace Order Stacks.Chow RingMilnor

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f] (c : PointOne Y)

instance isFinite_integralComponentMap (y : Y) : IsFinite (integralComponentMap f y) := by
  have : IsFinite (integralComponentMap f y ≫ (integralComponentAt (f y)).subschemeι) := by
    rw [integralComponentMap_subschemeι]
    infer_instance
  exact IsFinite.of_comp _ (integralComponentAt (f y)).subschemeι

instance surjective_integralComponentMap (y : Y) : Surjective (integralComponentMap f y) :=
  surjective_of_isDominant_of_isClosed_range _
    (integralComponentMap f y).isClosedMap.isClosed_range

theorem height_finite_image (y : Y) : height (f y) = height y := by
  apply WithBot.coe_injective
  rw [← height_genericPoint_integralComponent (f y), ← height_genericPoint_integralComponent y,
    ← topologicalKrullDim_eq_height_generic, ← topologicalKrullDim_eq_height_generic]
  exact (topologicalKrullDim_eq_of_isIntegralHom_of_surjective (integralComponentMap f y)).symm

/-- The point defining the reduced image curve. -/
abbrev curveImagePoint : PointOne X :=
  ⟨f c.val, (height_finite_image f c.val).trans c.property⟩

theorem curveImagePoint_val : (curveImagePoint f c).val = f c.val := rfl

/-- The natural finite surjective map of reduced curves. -/
abbrev curveImageMap :
    (integralComponentAt c.val).subscheme ⟶
      (integralComponentAt (curveImagePoint f c).val).subscheme :=
  integralComponentMap f c.val

theorem curveImageMap_dense : DenseRange (curveImageMap f c) :=
  (curveImageMap f c).surjective.denseRange

theorem curveImageMap_subschemeι :
    curveImageMap f c ≫ (integralComponentAt (curveImagePoint f c).val).subschemeι =
      (integralComponentAt c.val).subschemeι ≫ f :=
  integralComponentMap_subschemeι f c.val

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
