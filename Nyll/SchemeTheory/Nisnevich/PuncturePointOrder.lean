/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureDifferential
public import Nyll.SchemeTheory.Nisnevich.PuncturePoint
public import Nyll.SchemeTheory.Nisnevich.PunctureBranchUnit
public import Nyll.SchemeTheory.Nisnevich.Coniveau

/-! # The degree-two coniveau differential on a regular surface

The entry for a nonincident flag vanishes. For an incident flag
it is the order of a rational function in the one-dimensional
local domain cut out by the curve in the surface. The formula
allows singular curves and arbitrary residue fields. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open MilnorSupport

variable {S T : Finset (closedPoints X)} {z : closedPoints X}

open scoped DirectSum
open Stacks.Chow RingMilnor RingMilnor.Surface

attribute [local instance] IsNormal.stalk_normal

variable [IsIntegral X] [IsNoetherian X] [IsNormal X]
    (hd : coheight z.val = 2) [IsRegularLocalRing (X.presheaf.stalk z.val)]
    (p : PointOne X)

local notation "M" => absolute (symbolsFunctor 2) X
local notation "R" => X.presheaf.stalk z.val

open Classical in
theorem pointOrder_nonincident (he : ¬ p.val ⤳ z.val) (a : PointH (M) p.val 1) :
    pointOrder hd (coniveauDifferential (M) 1
      (DirectSum.of (fun r : PointOne X => PointH (M) r.val 1) p a) z) = 0 := by
  rw [coniveauDifferential_of]
  change pointOrder hd (closedPointLocalEquiv (M) z 2
    (projection (M) z 2 (pointBoundary (M) p 1 a))) = 0
  rw [pointBoundary_off_closure z p he, map_zero, map_zero]

variable (hp : p.val ⤳ z.val)

local notation "q" => incident hd p hp

theorem pointOrder_pointBoundary (a : PointH (M) p.val 1) :
    pointOrder hd (closedPointLocalEquiv (M) z 2
      (projection (M) z 2 (pointBoundary (M) p 1 a))) =
      branchOrder (dim_two_iff.mpr hd) (q).prime ((q).unitEquiv a) := by
  rw [pointBoundary_local hd p hp, pointOrder_boundary, germOrder_forgetPairs,
    residueEquiv_includeBranch, cycle_single]

open Classical in
theorem pointOrder_coniveauDifferential (a : PointH (M) p.val 1) :
    pointOrder hd (coniveauDifferential (M) 1
      (DirectSum.of (fun r : PointOne X => PointH (M) r.val 1) p a) z) =
      branchOrder (dim_two_iff.mpr hd) (q).prime ((q).unitEquiv a) := by
  rw [coniveauDifferential_of]
  exact pointOrder_pointBoundary hd p hp a

open Classical in
theorem pointOrder_lengths (a : PointH (M) p.val 1) :
    ∃ (r s : R) (hr : r ∉ (q).prime.val.asIdeal) (hs : s ∉ (q).prime.val.asIdeal),
      (q).unitEquiv a = Surface.germ (q).prime r hr - Surface.germ (q).prime s hs ∧
      pointOrder hd (coniveauDifferential (M) 1
        (DirectSum.of (fun w : PointOne X => PointH (M) w.val 1) p a) z) =
        ((Module.length ((R) ⧸ (q).prime.val.asIdeal)
          (((R) ⧸ (q).prime.val.asIdeal) ⧸
            Ideal.span {Ideal.Quotient.mk (q).prime.val.asIdeal r})).toNat : ℤ) -
        ((Module.length ((R) ⧸ (q).prime.val.asIdeal)
          (((R) ⧸ (q).prime.val.asIdeal) ⧸
            Ideal.span {Ideal.Quotient.mk (q).prime.val.asIdeal s})).toNat : ℤ) := by
  obtain ⟨r, s, hr, hs, e⟩ := exists_germ_sub (q).prime ((q).unitEquiv a)
  refine ⟨r, s, hr, hs, e, ?_⟩
  rw [pointOrder_coniveauDifferential hd p hp, e, branchOrder_germ_sub]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
