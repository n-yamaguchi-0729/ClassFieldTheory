/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.ProperPushforward
public import Nyll.SchemeTheory.Cycles.Zero.Class
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardChow

/-! # Computing the proper pushforward of a Chow class at closed points -/

public section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.ZeroCycle

variable {X Y : Scheme.{u}} (C : ChowSituation.{u}) [JacobsonSpace C.S]
    (hδ : ∀ s : C.S, IsClosed ({s} : Set C.S) → C.dimensionFunction s = 0)
    (p : X ⟶ C.S) [LocallyOfFiniteType p] [CompactSpace X]
    (q : Y ⟶ C.S) [LocallyOfFiniteType q] [CompactSpace Y]
    [JacobsonSpace Y] (f : X ⟶ Y) [IsProper f] (hf : f ≫ q = p)

include hδ in
/-- Restriction to the closed points computes proper pushforward of any
cycle of dimension zero. -/
theorem ofCycle_properPushforward (a : CycleGroup C p 0) :
    ofCycle (properPushforward C p q f hf 0 a).val = push f (ofCycle a.val) := by
  obtain ⟨z, rfl⟩ := (equiv C hδ p).surjective a
  have h : equiv C hδ q (push f z) =
      properPushforward C p q f hf 0 (equiv C hδ p z) :=
    DFunLike.congr_fun (equiv_push C hδ p q f hf) z
  rw [← h, equiv_val, ofCycle_toCycle, equiv_val, ofCycle_toCycle]

/-- Compatibility with pushforward on the Chow quotient. -/
theorem toChow_push
    (h : ProperPushforwardFactorsThroughRationalEquivalence C p q f hf 0) (a : ZeroCycle X) :
    toChow C hδ q (push f a) =
      properChowPushforward C p q f hf 0 h (toChow C hδ p a) := by
  rw [toChow, toChow, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    properChowPushforward_mk]
  exact congrArg (QuotientAddGroup.mk' _) (DFunLike.congr_fun (equiv_push C hδ p q f hf) a)

end AlgebraicGeometry.ZeroCycle
