/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.Chow
public import StacksFrontier.AlgebraicGeometry.Chow.Degrees.ZeroCycleDegree

/-! # Degrees in the closed-point presentation of zero-cycles -/

public section

universe u

open CategoryTheory TopologicalSpace Stacks.Chow

namespace AlgebraicGeometry.ZeroCycle

variable (C : ChowSituation.{u}) [Subsingleton C.S] [JacobsonSpace C.S]
    (h : ∀ s : C.S, C.dimensionFunction s = 0)
    {X : Scheme.{u}} (p : X ⟶ C.S) [IsProper p] [CompactSpace X]

/-- For a one-point base of dimension zero, Stacks pushforward to the base
sums the closed-point coefficients weighted by their residue degrees. -/
theorem cycleDegree_equiv (s : C.S) (z : ZeroCycle X) :
    cycleDegree C p s (equiv C (fun y _ ↦ h y) p z) = degree p z := by
  rw [cycleDegree_eq_degree C h, equiv_val]
  exact DFunLike.congr_fun (degree_toCycle p) z

end AlgebraicGeometry.ZeroCycle
