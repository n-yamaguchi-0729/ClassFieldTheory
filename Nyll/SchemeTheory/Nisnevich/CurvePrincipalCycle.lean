/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDivisorDepth
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportOpenCycle
public import Nyll.SchemeTheory.Cycles.Zero.PushCoordinates

/-! # Principal cycles of one-dimensional points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace Order Stacks.Chow RingMilnor

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable {X : Scheme.{u}} (c : PointOne X)

local notation "V" => integralComponentAt c.val
local notation "Z" => Scheme.IdealSheafData.subscheme V
local notation "i" => Scheme.IdealSheafData.subschemeι V

theorem pointOne_dimension : topologicalKrullDim Z = 1 := by
  rw [topologicalKrullDim_eq_height_generic, height_genericPoint_integralComponent, c.property]
  rfl

theorem pointOne_of_subscheme (W : X.IdealSheafData) [hW : IsIntegral W.subscheme]
    (h : topologicalKrullDim W.subscheme = 1) :
    ∃ p : PointOne X, integralComponentAt p.val = W := by
  have hh := height_genericPoint_integralComponent (genericPointOf W hW)
  have hs : ∀ D : X.IdealSheafData, [IsIntegral D.subscheme] →
      topologicalKrullDim D.subscheme = 1 → height (genericPoint D.subscheme) = 1 := by
    intro D hD he
    rw [topologicalKrullDim_eq_height_generic] at he
    exact WithBot.coe_injective he
  have ht : topologicalKrullDim (integralComponentAt (genericPointOf W hW)).subscheme = 1 := by
    rwa [integralComponentAt_genericPointOf]
  exact ⟨⟨_, hh.symm.trans (hs _ ht)⟩, integralComponentAt_genericPointOf W hW⟩

variable [IsNoetherian X] [JacobsonSpace X]

/-- The pushforward of a principal divisor along the reduced point closure. -/
def curvePrincipalCycle : Additive (Z).functionFieldˣ →+ ZeroCycle X :=
  let _ : CompactSpace (Z) := QuasiCompact.compactSpace_of_compactSpace (i)
  let _ : IsNoetherian (Z) := {}
  (ZeroCycle.push i).comp ((milnorOrderCycle Z).comp
    (unitsEquiv (Z).functionField).symm.toAddMonoidHom)

theorem curvePrincipalCycle_incident (a : Additive (Z).functionFieldˣ)
    (x : closedPoints X) (h : c.val ⤳ x.val) :
    curvePrincipalCycle c a x = (Z).ord a.toMul ⟨x.val, h.mem_closure⟩ := by
  let y : (Z) := ⟨x.val, h.mem_closure⟩
  have hy : IsClosed ({y} : Set (Z)) := by
    have he : ({y} : Set (Z)) = (i) ⁻¹' {x.val} := by
      ext z
      exact (i).isClosedEmbedding.injective.eq_iff.symm
    rw [he]
    exact (mem_closedPoints_iff.mp x.property).preimage (i).continuous
  let z : closedPoints (Z) := ⟨y, hy⟩
  let _ : CompactSpace (Z) := QuasiCompact.compactSpace_of_compactSpace (i)
  let _ : IsNoetherian (Z) := {}
  change ZeroCycle.push (i) (milnorOrderCycle (Z) ((unitsEquiv (Z).functionField).symm a))
    ((i).onClosedPoints z) = _
  rw [ZeroCycle.push_apply_onClosedPoints, milnorOrderCycle_apply, AddEquiv.apply_symm_apply]

theorem curvePrincipalCycle_nonincident (a : Additive (Z).functionFieldˣ)
    (x : closedPoints X) (h : ¬ c.val ⤳ x.val) :
    curvePrincipalCycle c a x = 0 := by
  rw [curvePrincipalCycle, AddMonoidHom.comp_apply]
  apply ZeroCycle.push_apply_of_notMem_range
  rw [Scheme.IdealSheafData.range_subschemeι, coe_support_integralComponentAt]
  exact fun hx => h (specializes_iff_mem_closure.mpr hx)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
