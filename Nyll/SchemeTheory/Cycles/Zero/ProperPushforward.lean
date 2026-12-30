/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.Chow

/-! # Compatibility with proper pushforward on Stacks cycles -/

public section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.ZeroCycle

variable {X Y : Scheme.{u}} (C : ChowSituation.{u}) [JacobsonSpace C.S]
    (hδ : ∀ s : C.S, IsClosed ({s} : Set C.S) → C.dimensionFunction s = 0)
    (p : X ⟶ C.S) [LocallyOfFiniteType p]
    [CompactSpace X] (q : Y ⟶ C.S) [LocallyOfFiniteType q] [CompactSpace Y]
    [JacobsonSpace Y]

/-- The closed-point presentation intertwines residue-weighted pushforward with
proper pushforward defined using the dimension function. -/
theorem equiv_push (f : X ⟶ Y) [IsProper f] (hf : f ≫ q = p) :
    (equiv C hδ q).toAddMonoidHom.comp (push f) =
      (properPushforwardHom C p q f hf 0).comp (equiv C hδ p).toAddMonoidHom := by
  classical
  apply hom_ext
  intro x
  apply Subtype.ext
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, push_point, map_nsmul,
    properPushforwardHom_apply]
  have hc : relativeDimension C.dimensionFunction q (f x.val) = 0 :=
    relativeDimension_eq_zero_of_isClosed C hδ q _ (f.onClosedPoints x).property
  rw [properPushforward_single C p q f hf 0 x.val _
    (toCycle_point x), ite_eq_left hc]
  change f.residueDegree x.val • toCycle (point (f.onClosedPoints x)) = _
  rw [toCycle_point]
  apply Function.locallyFinsuppWithin.ext
  intro y
  rw [Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
    Function.locallyFinsuppWithin.single_apply, Function.locallyFinsuppWithin.single_apply]
  change (_ • if y = f x.val then (1 : ℤ) else 0) = if y = f x.val then _ else _
  split
  · rw [nsmul_eq_mul, mul_one]
  · exact smul_zero _

end AlgebraicGeometry.ZeroCycle
