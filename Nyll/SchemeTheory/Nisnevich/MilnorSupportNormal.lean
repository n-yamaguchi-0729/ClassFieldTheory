/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurve

import StacksFrontier.RingTheory.DiscreteValuationRing.TFAE

/-! # Closed stalks on one-dimensional normal schemes -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace Order

variable {X : Scheme.{u}} [IsIntegral X] (hd : height (genericPoint X) = 1)
    (x : closedPoints X)

include hd in
theorem coheight_closedPoint : coheight x.val = 1 := by
  have hx : x.val < genericPoint X :=
    by
      have h : x.val ≤ genericPoint X := genericPoint_specializes _
      have he : x.val ≠ genericPoint X := fun e => (genericOne hd).not_isClosed
        (show IsClosed ({genericPoint X} : Set X) from e ▸ mem_closedPoints_iff.mp x.property)
      exact ⟨h, fun h' => he ((show x.val ⤳ genericPoint X from h').antisymm h).eq⟩
  refine le_antisymm ?_ (le_add_self.trans (coheight_add_one_le hx))
  rw [← Nat.cast_one]
  apply coheight_le_coe_iff.mpr
  intro y hy
  have he : genericPoint X = y := by
    by_contra hne
    have hc := isClosed_of_strict_specialization hd.le (genericPoint_specializes _) hne
    exact ne_of_lt hy (Set.mem_singleton_iff.mp
      (hc.closure_subset (specializes_iff_mem_closure.mp hy.le)))
  have ht : IsMax (genericPoint X) := fun _ _ => genericPoint_specializes _
  rw [← he, ht.coheight_eq_zero, Nat.cast_one]
  exact zero_lt_one

include hd in
theorem dvr_closedPoint [IsLocallyNoetherian X] [IsNormal X] :
    IsDiscreteValuationRing (X.presheaf.stalk x.val) := by
  let R := X.presheaf.stalk x.val
  have hdim : ringKrullDim (X.presheaf.stalk x.val) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, coheight_closedPoint hd x, WithBot.coe_one]
  have h : IsNoetherianRing R ∧ IsLocalRing R ∧ IsDomain R ∧ IsIntegrallyClosed R ∧
      ringKrullDim R = 1 :=
    ⟨inferInstance, inferInstance, inferInstance, IsNormal.stalk_normal x.val, hdim⟩
  obtain ⟨_, hv⟩ := ((isDiscreteValuationRing_tfae R).out 5 1).mp h
  exact hv

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
