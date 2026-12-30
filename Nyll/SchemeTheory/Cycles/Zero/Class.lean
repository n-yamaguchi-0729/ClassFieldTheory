/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.Chow
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalenceDefs

/-! # Closed-point generators for the Chow group of zero-cycles -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.ZeroCycle

variable {X Y : Scheme.{u}} (C : ChowSituation.{u}) [JacobsonSpace C.S]
    (hδ : ∀ s : C.S, IsClosed ({s} : Set C.S) → C.dimensionFunction s = 0)
    (p : X ⟶ C.S) [LocallyOfFiniteType p]
    [CompactSpace X]

/-- The class of a zero-cycle in the existing Chow group. -/
def toChow : ZeroCycle X →+ chowGroup C p 0 :=
  (QuotientAddGroup.mk' (rationalEquivalences C p 0)).comp
    (equiv C hδ p).toAddMonoidHom

/-- Every Chow class is represented by a finite sum of closed points. -/
theorem toChow_surjective : Function.Surjective (toChow C hδ p) :=
  (QuotientAddGroup.mk'_surjective (rationalEquivalences C p 0)).comp
    (equiv C hδ p).surjective

/-- The class of a representative is zero exactly when its algebraic cycle
is rationally equivalent to zero. -/
theorem toChow_eq_zero_iff (z : ZeroCycle X) :
    toChow C hδ p z = 0 ↔ equiv C hδ p z ∈ rationalEquivalences C p 0 :=
  QuotientAddGroup.eq_zero_iff _

include hδ in
/-- Homomorphisms on the Chow group can be checked on individual closed points. -/
theorem chow_hom_ext {A : Type*} [AddCommGroup A] {f g : chowGroup C p 0 →+ A}
    (h : ∀ x, f (toChow C hδ p (point x)) = g (toChow C hδ p (point x))) : f = g := by
  have he : f.comp (toChow C hδ p) = g.comp (toChow C hδ p) := hom_ext h
  apply AddMonoidHom.ext
  intro a
  obtain ⟨z, rfl⟩ := toChow_surjective C hδ p a
  exact DFunLike.congr_fun he z

end AlgebraicGeometry.ZeroCycle
