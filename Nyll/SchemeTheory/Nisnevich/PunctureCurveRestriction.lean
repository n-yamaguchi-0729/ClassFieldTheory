/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureCurveFamily
public import Nyll.SchemeTheory.Nisnevich.PunctureRelativeDifferential

/-! # Computing the coniveau differential by restriction to a puncture

Restrict a finite tuple indexed by curves to the branches at a
closed point. The corresponding supported class on the puncture,
after forgetting supports and taking the boundary, is exactly the
component of the coniveau differential at that point. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open scoped DirectSum
open MilnorSupport

variable [IsIntegral X] [NoetherianSpace X] {z : closedPoints X}
    (hd : ∀ w : closedPoints X, coheight w.val = 2)

omit [IsIntegral X] in
theorem curveOfBranch_injective : Function.Injective (curveOfBranch hd (z := z)) :=
  fun _ _ e => Subtype.ext (congrArg (fun p : PointOne X => p.val) e)

/-- Restriction of a family of local classes on curves to the branches through a point. -/
def curveRestriction (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (z : closedPoints X) (n : ℕ) :
    (⨁ p : PointOne X, PointH F p.val n) →+ ⨁ q : Branch z.val, PointH F q.val n where
  toFun := DFinsupp.comapDomain (curveOfBranch hd) (curveOfBranch_injective hd)
  map_zero' := DFinsupp.comapDomain_zero _ _
  map_add' := DFinsupp.comapDomain_add _ _

omit [IsIntegral X] in
theorem curveRestriction_apply (a : ⨁ p : PointOne X, PointH F p.val n) (q : Branch z.val) :
    curveRestriction hd F z n a q = a (curveOfBranch hd q) := rfl

open Classical in
theorem curveRestriction_of (p : PointOne X) (h : p.val ⤳ z.val) (a : PointH F p.val n) :
    curveRestriction hd F z n (DirectSum.of (fun r : PointOne X => PointH F r.val n) p a) =
      DirectSum.of (fun q : Branch z.val => PointH F q.val n) (incident (hd z) p h) a :=
  DFinsupp.comapDomain_single (β := fun r : PointOne X => PointH F r.val n)
    (curveOfBranch hd) (curveOfBranch_injective hd) (incident (hd z) p h) a

omit [IsIntegral X] in
open Classical in
theorem curveRestriction_nonincident (p : PointOne X) (h : ¬ p.val ⤳ z.val)
    (a : PointH F p.val n) :
    curveRestriction hd F z n (DirectSum.of (fun r : PointOne X => PointH F r.val n) p a) = 0 := by
  apply DFinsupp.ext
  intro q
  have he : curveOfBranch hd q ≠ p := by
    rintro rfl
    exact h q.property.1
  rw [curveRestriction_apply, DirectSum.of_eq_of_ne _ _ _ he, DFinsupp.zero_apply]
  rfl

/-- The germ with supports on the branches defined by the tuple on curves. -/
def localizeCurves (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (z : closedPoints X) (n : ℕ) :
    (⨁ p : PointOne X, PointH F p.val n) →+ PairGerm F z.val n :=
  (branchSum (hd z) F n).comp (curveRestriction hd F z n)

theorem component_localizeCurves (q : Branch z.val) (a : ⨁ p : PointOne X, PointH F p.val n) :
    component q (hd z) F n (localizeCurves hd F z n a) = a (curveOfBranch hd q) :=
  component_branchSum (hd z) q (curveRestriction hd F z n a)

theorem coniveauDifferential_local (a : ⨁ p : PointOne X, PointH F p.val n) :
    coniveauDifferential F n a z =
      germBoundary F z.val n (forgetPairs F z.val n (localizeCurves hd F z n a)) := by
  classical
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, DFinsupp.zero_apply, map_zero, map_zero, map_zero]
  | of p b =>
    rw [localizeCurves, AddMonoidHom.comp_apply]
    by_cases h : p.val ⤳ z.val
    · rw [curveRestriction_of hd p h, branchSum_of, coniveauDifferential_of]
      exact pointBoundary_local (hd z) p h b
    · rw [curveRestriction_nonincident hd p h, coniveauDifferential_of,
        map_zero, map_zero, map_zero]
      change closedPointLocalEquiv F z (n + 1)
        (projection F z (n + 1) (pointBoundary F p n b)) = 0
      rw [pointBoundary_off_closure z p h, map_zero]
  | add a b ha hb => rw [map_add, DFinsupp.add_apply, map_add, map_add, map_add, ha, hb]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
