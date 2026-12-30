/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.OverField

/-! # Degree and proper pushforward on the Chow group of zero-cycles -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.ChowZero

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p]

/-- The degree defined by Stacks pushforward to the spectrum of the field. -/
def degree : ChowZero p →+ ℤ :=
  chowDegree (fieldChowSituation k) (fieldChowSituation_dimensionFunction k) p
    (IsLocalRing.closedPoint k)

/-- Computing the degree reduces to the weighted sum over closed points. -/
@[simp]
theorem degree_classOf (a : ZeroCycle X) :
    degree p (classOf p a) = ZeroCycle.degree p a := by
  have := QuasiCompact.compactSpace_of_compactSpace p
  exact (chowDegree_mk (fieldChowSituation k) (fieldChowSituation_dimensionFunction k) p
    (IsLocalRing.closedPoint k) (ZeroCycle.equiv (fieldChowSituation k) (fun _ _ ↦ rfl) p a)).trans
      (ZeroCycle.cycleDegree_equiv (fieldChowSituation k)
        (fieldChowSituation_dimensionFunction k) p _ a)

/-- The degree of the proper pushforward is the original degree. -/
theorem degree_push (q : Y ⟶ Spec (.of k)) [IsProper q] (f : X ⟶ Y) [IsProper f]
    (h : f ≫ q = p) (b : ChowZero p) : degree q (push p q f h b) = degree p b := by
  have := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨a, rfl⟩ := classOf_surjective p b
  rw [push_classOf, degree_classOf, degree_classOf]
  exact (DFunLike.congr_fun (ZeroCycle.degree_push f q) a).trans
    (congrArg (fun r ↦ ZeroCycle.degree r a) h)

end AlgebraicGeometry.ChowZero
