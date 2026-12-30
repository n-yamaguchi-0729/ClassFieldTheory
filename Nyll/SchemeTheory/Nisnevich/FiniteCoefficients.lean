/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.OpenCoefficients
public import Nyll.SchemeTheory.Nisnevich.FiniteBoundary

/-! # Change of coefficients for finite closed supports

The decomposition into summands indexed by individual closed points
commutes with changes of the coefficient sheaf, as does the boundary
from the open obtained by deleting those points. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open scoped DirectSum

variable {X : Scheme.{u}}
    {F G L : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} (t : F ⟶ G) {n : ℕ}
variable {x : closedPoints X} {S T : Finset (closedPoints X)}

/-- Change coefficients, keeping the finite support fixed. -/
def finiteMap (S : Finset (closedPoints X)) (n : ℕ) :
    FiniteSupportH F S n →+ FiniteSupportH G S n :=
  relMap t (le_top : punctured S ≤ ⊤) n

theorem finiteMap_enlarge (h : S ⊆ T) (a : FiniteSupportH F S n) :
    finiteMap t T n (enlargeSupport F h n a) = enlargeSupport G h n (finiteMap t S n a) :=
  relMap_relRes t le_top le_top (punctured_antitone h) le_rfl a

theorem finiteMap_pointSupport (h : x ∈ S) (a : ClosedPointH F x n) :
    finiteMap t S n (pointSupport F h n a) = pointSupport G h n (finiteMap t {x} n a) :=
  finiteMap_enlarge t (Finset.singleton_subset_iff.mpr h) a

theorem finiteMap_forget (a : FiniteSupportH F S n) :
    openMap t ⊤ n (forgetFinite F S n a) = forgetFinite G S n (finiteMap t S n a) :=
  openMap_relForget t (le_top : punctured S ≤ ⊤) a

/-- Change coefficients separately at each closed point. -/
def closedSumMap (n : ℕ) : ClosedSum F n →+ ClosedSum G n :=
  DirectSum.map fun x : closedPoints X => finiteMap t {x} n

theorem closedSumMap_pointIn (a : ClosedPointH F x n) :
    closedSumMap t n (pointIn F x n a) = pointIn G x n (finiteMap t {x} n a) := by
  classical
  exact DirectSum.map_of (fun y : closedPoints X => finiteMap t {y} n) x a

theorem closedSumMap_fromFinite (a : FiniteSupportH F S n) :
    closedSumMap t n (fromFinite F S n a) = fromFinite G S n (finiteMap t S n a) := by
  have he : (closedSumMap t n).comp (fromFinite F S n) =
      (fromFinite G S n).comp (finiteMap t S n) := by
    apply finiteSupport_ext
    intro x hx b
    rw [AddMonoidHom.comp_apply, fromFinite_pointSupport, closedSumMap_pointIn,
      AddMonoidHom.comp_apply, finiteMap_pointSupport, fromFinite_pointSupport]
  exact DFunLike.congr_fun he a

theorem closedToOpen_natural (a : ClosedSum F n) :
    openMap t ⊤ n (closedToOpen F n a) = closedToOpen G n (closedSumMap t n a) := by
  obtain ⟨S, b, rfl⟩ := exists_fromFinite a
  rw [closedSumMap_fromFinite, closedToOpen_fromFinite, closedToOpen_fromFinite, finiteMap_forget]

theorem closedSumMap_finiteBoundary (a : OpenH F (punctured S) n) :
    closedSumMap t (n + 1) (finiteBoundary F S n a) =
      finiteBoundary G S n (openMap t (punctured S) n a) :=
  (closedSumMap_fromFinite t (S := S) (n := n + 1)
    (relBoundary F (le_top : punctured S ≤ ⊤) n a)).trans
      (congrArg (fromFinite G S (n + 1)) (relMap_relBoundary t (le_top : punctured S ≤ ⊤) a))

end AlgebraicGeometry.Scheme.Nisnevich
