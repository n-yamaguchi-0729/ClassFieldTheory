/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorCurveApproximation
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeComponent

/-! # Simultaneous approximation of relative point classes

The prescribed closed points need not lie on the support of the ideal.
At points outside that support the relation is the ordinary tame residue.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor

variable {X : Scheme.{u}} [IsIntegral X] [X.IsSeparated]

attribute [local instance] smallNisnevichGrothendieck

variable [IsNoetherian X] [IsNormal X] (hd : height (genericPoint X) = 1)
    (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

/-- Specify finitely many entries of the relative coniveau differential. -/
theorem exists_curveRelativeDifferential {ι : Type*} [Finite ι] (p : ι → closedPoints X)
    (hp : Function.Injective p) (n : ℕ)
    (b : ∀ i, PointH (relative (symbolsFunctor (n + 1)) I) (p i).val 1) :
    ∃ a : K X.functionField (n + 1),
      ∀ i, curveRelativeDifferential hd hi (n + 1) a (p i) = b i := by
  choose t ht using fun i =>
    curveRelativeComponent_surjective hd I hi (p i) (Nat.succ_pos n) (b i)
  let J := fun i => I.stalkIdeal (p i).val
  obtain ⟨a, ha⟩ := curveDiagonal_surjective hd p hp J
    (fun i => stalkIdeal_ne_bot_of_generic I hi (p i).val) n
    (fun i => QuotientAddGroup.mk (t i))
  refine ⟨a, fun i => ?_⟩
  let f := curveRelativeComponent hd I hi (p i) (n + 1)
  have h : a - t i ∈ f.ker := by
    rw [show f.ker = _ from curveRelativeComponent_ker hd I hi (p i) (Nat.succ_pos n)]
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' _ (a - t i) = 0
    rw [map_sub, sub_eq_zero]
    exact congrFun ha i
  exact ((sub_eq_zero.mp (by rw [← map_sub]; exact AddMonoidHom.mem_ker.mp h :
    f a - f (t i) = 0))).trans (ht i)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
