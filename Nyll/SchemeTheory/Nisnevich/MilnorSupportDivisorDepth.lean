/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormalizationDepth
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportBranchModulus
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension

/-! # Principal congruences on the normalization of a divisor

Fixing a prime divisor gives one exponent for all points where it
meets the modulus, regardless of the number of branches at a point. -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace Order Stacks.Chow RingMilnor RingMilnor.Surface Puncture

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable {X Y : Scheme.{u}}

theorem height_genericPoint_integralComponent (p : X) :
    height (genericPoint (integralComponentAt p).subscheme) = height p := by
  let i := (integralComponentAt p).subschemeι
  have hle {a b : (integralComponentAt p).subscheme} : i a ≤ i b ↔ a ≤ b :=
    i.isClosedEmbedding.isInducing.specializes_iff
  have hlt {a b : (integralComponentAt p).subscheme} : i a < i b ↔ a < b := by
    simp only [lt_iff_le_not_ge, hle]
  refine (height_eq_of_strictMono i (fun _ _ => hlt.mpr) ?_ _).trans
    (congrArg height (show i (genericPoint _) = p from genericPointOf_integralComponentAt p))
  intro a b hb
  obtain ⟨c, rfl⟩ := (show b ∈ Set.range i from
    (Scheme.le_iff_specializes.mp hb.le).mem_closed i.isClosedEmbedding.isClosed_range ⟨a, rfl⟩)
  exact ⟨c, hlt.mp hb, rfl⟩

variable [IsIntegral X] [IsIntegral Y]
    (hd : height (genericPoint X) = 1) (f : Y ⟶ X) [IsFinite f] (hb : IsBirational f)

include hd hb in
theorem height_genericPoint_finite_birational : height (genericPoint Y) = 1 := by
  have : Surjective f := ⟨Set.range_eq_univ.mp
    (f.isClosedMap.isClosed_range.closure_eq.symm.trans hb.isDominant.denseRange.closure_eq)⟩
  have h := topologicalKrullDim_eq_of_isIntegralHom_of_surjective f
  rw [topologicalKrullDim_eq_height_generic, topologicalKrullDim_eq_height_generic, hd] at h
  exact WithBot.coe_injective h

variable [IsNoetherian X] [IsLocallyNoetherian Y] [IsNormal Y]
    (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

include hd hi in
theorem exists_normalization_principal_depth :
    ∃ N : ℕ, 0 < N ∧ ∀ (x : X) (_ : x ∈ closedPoints X) (_ : x ∈ I.support)
      (a : X.functionFieldˣ), (∀ y : closedPoints Y, f y.val = x →
        Units.map (f.denseFieldMap hb.isDominant.denseRange).toMonoidHom a ∈
          DVR.principal Y.functionField (((I.comap f).stalkIdeal y.val) ^ N)) →
      a ∈ DVR.principal X.functionField (I.stalkIdeal x) := by
  have hdY := height_genericPoint_finite_birational hd f hb
  obtain ⟨N, h⟩ := exists_normalization_symbol_depth hd hdY f hb.isDominant.denseRange hb I hi 1
  refine ⟨N + 1, Nat.succ_pos _, fun x hxc hx a ha => ?_⟩
  have hm := (mem_fractionCongruence_one_iff _ X.functionField _).mp
    (h ⟨⟨x, hxc⟩, hx⟩ (fun _ => a) 0 (fun y hy => by
      rw [IdealSheafData.stalkIdeal_pow]
      exact ha y hy))
  change (toUnits (symbol (fun _ : Fin 1 => a))).toMul ∈ _ at hm
  rw [toUnits_symbol] at hm
  exact hm

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
