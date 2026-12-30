/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.IntegerPrincipal
public import Nyll.SchemeTheory.Nisnevich.PunctureDifferential
public import Nyll.SchemeTheory.Nisnevich.CurveSource

/-! # Closed points and integral curves on arithmetic surfaces -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

variable {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    (hd : topologicalKrullDim X = 2)

omit [IsIntegral X] in
private theorem lt_of_generalization {x y : X} (h : y ⤳ x) (hne : x ≠ y) : x < y :=
  ⟨h, fun he => hne ((show x ⤳ y from he).antisymm h).eq⟩

include p hd in
theorem coheight_closedPoint (x : closedPoints X) : coheight x.val = 2 := by
  refine le_antisymm ?_ ?_
  · have h := coheight_le_krullDim x.val
    rw [topologicalKrullDim, krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))] at hd
    rw [hd] at h
    exact WithBot.coe_le_coe.mp h
  have hne : genericPoint X ≠ x.val := by
    intro e
    have ht : IsMin x.val := by
      intro y hy
      have hc := mem_closedPoints_iff.mp x.property
      exact (Set.mem_singleton_iff.mp (hc.closure_subset
        (specializes_iff_mem_closure.mp hy))).ge
    rw [topologicalKrullDim_eq_height_generic, e, ht.height_eq_zero] at hd
    exact (by decide : (0 : ℕ∞) ≠ 2) (WithBot.coe_injective hd)
  by_contra hh
  have hi : IsImmediateSpecialization (genericPoint X) x.val := by
    refine ⟨genericPoint_specializes _, hne, ?_⟩
    intro z hz hzx
    by_cases h : z = genericPoint X
    · exact Or.inl h
    right
    by_contra hx
    have h₁ : z < genericPoint X := lt_of_generalization hz h
    have h₂ : x.val < z := lt_of_generalization hzx (Ne.symm hx)
    have h₃ : 1 ≤ coheight z := le_add_self.trans (coheight_add_one_le h₁)
    exact hh ((add_le_add_left h₃ 1).trans (coheight_add_one_le h₂))
  exact (by decide : (2 : WithBot ℕ∞) ≠ 1)
    (hd.symm.trans (arithmetic_dimension_one_of_immediate p (𝟙 X) x hi))

include hd in
theorem coheight_curve (c : PointOne X) : coheight c.val = 1 := by
  have hg : height (genericPoint X) = 2 := by
    rw [topologicalKrullDim_eq_height_generic] at hd
    exact WithBot.coe_injective hd
  have hg' : c.val < genericPoint X := by
    refine lt_of_generalization (genericPoint_specializes _) fun he => ?_
    exact (by decide : (1 : ℕ∞) ≠ 2) (c.property.symm.trans ((congrArg height he).trans hg))
  refine le_antisymm ?_ (le_add_self.trans (coheight_add_one_le hg'))
  refine (coheight_le_coe_iff (n := 1)).mpr ?_
  intro y hy
  have h : y = genericPoint X := by
    by_contra he
    have h₁ := height_add_one_le hy
    have h₂ := height_add_one_le (lt_of_generalization (genericPoint_specializes y) he)
    rw [c.property] at h₁
    rw [hg] at h₂
    exact (by decide : ¬ ((1 : ℕ∞) + 1 + 1 ≤ 2)) ((add_le_add_left h₁ 1).trans h₂)
  have hm : IsMax (genericPoint X) := fun _ _ => genericPoint_specializes _
  rw [h, hm.coheight_eq_zero, Nat.cast_one]
  exact zero_lt_one

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
