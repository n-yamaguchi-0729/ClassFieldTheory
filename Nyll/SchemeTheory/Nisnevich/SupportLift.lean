/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.FiniteSupport

/-! # The coproduct property of cohomology on a finite support -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    {S T R : Finset (closedPoints X)} {x : closedPoints X} {n : ℕ} {P : Type*} [AddCommGroup P]

/-- Maps out of a finite support are determined by the closed-point
summands. -/
theorem finiteSupport_ext (g k : FiniteSupportH F S n →+ P)
    (h : ∀ x : closedPoints X, ∀ hx : x ∈ S, ∀ a : ClosedPointH F x n,
      g (pointSupport F hx n a) = k (pointSupport F hx n a)) : g = k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    apply AddMonoidHom.ext
    intro a
    rw [finiteSupportH_empty a, map_zero, map_zero]
  | @insert x S hx ih =>
    let i := enlargeSupport F (Finset.subset_insert x S) n
    have he : g.comp i = k.comp i := by
      apply ih
      intro y hy a
      change g (enlargeSupport F _ _ (pointSupport F hy n a)) =
        k (enlargeSupport F _ _ (pointSupport F hy n a))
      rw [enlargeSupport_point]
      exact h _ _ _
    apply AddMonoidHom.ext
    intro a
    obtain ⟨⟨b, c⟩, rfl⟩ := (insertSupportEquiv F hx n).surjective a
    rw [insertSupportEquiv_apply, map_add, map_add, h]
    exact congrArg (_ + ·) (DFunLike.congr_fun he c)

theorem exists_finiteSupport_lift (S : Finset (closedPoints X))
    (f : ∀ x : closedPoints X, ClosedPointH F x n →+ P) :
    ∃ g : FiniteSupportH F S n →+ P, ∀ x : closedPoints X, ∀ hx : x ∈ S,
      ∀ a : ClosedPointH F x n, g (pointSupport F hx n a) = f x a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun x hx => (Finset.notMem_empty x hx).elim⟩
  | @insert x S hx ih =>
    obtain ⟨k, hk⟩ := ih
    let e := insertSupportEquiv F hx n
    let g := ((f x).coprod k).comp e.symm.toAddMonoidHom
    have he (b : ClosedPointH F x n) (c : FiniteSupportH F S n) :
        g (pointSupport F (Finset.mem_insert_self x S) n b +
          enlargeSupport F (Finset.subset_insert x S) n c) = f x b + k c := by
      rw [← insertSupportEquiv_apply hx]
      change ((f x).coprod k) (e.symm (e (b, c))) = _
      rw [AddEquiv.symm_apply_apply]
      rfl
    refine ⟨g, fun y hy a => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | h
    · simpa only [map_zero, add_zero] using he a 0
    · simpa only [map_zero, zero_add, enlargeSupport_point, hk] using
        he 0 (pointSupport F h n a)

/-- Assemble maps out of closed-point cohomology into a map on any
finite support. -/
def finiteSupportLift (S : Finset (closedPoints X))
    (f : ∀ x : closedPoints X, ClosedPointH F x n →+ P) : FiniteSupportH F S n →+ P :=
  (exists_finiteSupport_lift S f).choose

theorem finiteSupportLift_point (f : ∀ x : closedPoints X, ClosedPointH F x n →+ P)
    (hx : x ∈ S) (a : ClosedPointH F x n) :
    finiteSupportLift S f (pointSupport F hx n a) = f x a :=
  (exists_finiteSupport_lift S f).choose_spec x hx a

theorem finiteSupportLift_enlarge (f : ∀ x : closedPoints X, ClosedPointH F x n →+ P)
    (h : S ⊆ T) (a : FiniteSupportH F S n) :
    finiteSupportLift T f (enlargeSupport F h n a) = finiteSupportLift S f a := by
  have e : (finiteSupportLift T f).comp (enlargeSupport F h n) = finiteSupportLift S f := by
    apply finiteSupport_ext
    intro y hy b
    rw [AddMonoidHom.comp_apply, enlargeSupport_point, finiteSupportLift_point,
      finiteSupportLift_point]
  exact DFunLike.congr_fun e a

end AlgebraicGeometry.Scheme.Nisnevich
