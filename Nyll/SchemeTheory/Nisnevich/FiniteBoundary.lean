/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.ClosedSum
public import Nyll.SchemeTheory.Nisnevich.OpenSupports

/-! # The boundary of a class away from finitely many closed points

The map to global cohomology is surjective in top degree. Its kernel
is the union of the images of the boundary maps from the punctured
scheme. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    {S T R : Finset (closedPoints X)} {x : closedPoints X} {n : ℕ}

/-- Boundary at the finite set of punctures, as a sum of local classes. -/
def finiteBoundary (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (S : Finset (closedPoints X)) (n : ℕ) :
    OpenH F (punctured S) n →+ ClosedSum F (n + 1) :=
  (fromFinite F S (n + 1)).comp (relBoundary F (le_top : punctured S ≤ ⊤) n)

theorem finiteBoundary_res (h : S ⊆ T) (a : OpenH F (punctured S) n) :
    finiteBoundary F T n (openRes F (punctured_antitone h) n a) = finiteBoundary F S n a := by
  have he : relBoundary F (le_top : punctured T ≤ ⊤) n (openRes F (punctured_antitone h) n a) =
      enlargeSupport F h (n + 1) (relBoundary F (le_top : punctured S ≤ ⊤) n a) :=
    relBoundary_res _ _ (punctured_antitone h) le_rfl a
  exact (congrArg (fromFinite F T (n + 1)) he).trans (fromFinite_enlarge h _)

theorem closedToOpen_finiteBoundary (a : OpenH F (punctured S) n) :
    closedToOpen F (n + 1) (finiteBoundary F S n a) = 0 := by
  let b : FiniteSupportH F S (n + 1) := relBoundary F (le_top : punctured S ≤ ⊤) n a
  exact (closedToOpen_fromFinite b).trans
    ((relForget_eq_zero_iff (F := F) (n := n) (le_top : punctured S ≤ ⊤) b).mpr ⟨a, rfl⟩)

theorem closedToOpen_eq_zero_iff (d : ClosedSum F (n + 1)) :
    closedToOpen F (n + 1) d = 0 ↔
      ∃ (S : Finset (closedPoints X)) (a : OpenH F (punctured S) n),
        finiteBoundary F S n a = d := by
  constructor
  · obtain ⟨S, b, rfl⟩ := exists_fromFinite d
    rw [closedToOpen_fromFinite]
    intro hb
    obtain ⟨a, ha⟩ :=
      (relForget_eq_zero_iff (F := F) (n := n) (le_top : punctured S ≤ ⊤) b).mp hb
    exact ⟨S, a, congrArg (fromFinite F S (n + 1)) ha⟩
  · rintro ⟨S, a, rfl⟩
    exact closedToOpen_finiteBoundary a

/-- Finite supports suffice to generate cohomology in top degree. -/
theorem closedToOpen_surjective [IsNoetherian X] (hd : topologicalKrullDim X ≤ n)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) :
    Function.Surjective (closedToOpen F n) := by
  intro a
  obtain ⟨S, hs⟩ := exists_finite_support hd a
  obtain ⟨b, hb⟩ := (openRes_eq_zero_iff _ _).mp hs
  exact ⟨fromFinite F S n b, (closedToOpen_fromFinite b).trans hb⟩

end AlgebraicGeometry.Scheme.Nisnevich
