/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PuncturedClosed
public import Nyll.SchemeTheory.Nisnevich.OpenRestriction
public import Nyll.SchemeTheory.Nisnevich.RestrictionCohomology

/-! # The punctured spectrum formula on its own Nisnevich site -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {A : X.Opens} (x : closedPoints X)
    (h : A = punctured {x}) {R : Type u} [CommRing R] [HenselianLocalRing R]
    (e : Spec (.of R) ≅ X) {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

include h e in
/-- Equation (8) with ordinary global cohomology on the punctured spectrum. -/
def henselianPunctureEquiv (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    Sheaf.H.{u + 1} ((openRestriction A).obj F) (n + 1) ≃+ PointH F x.val (n + 2) :=
  (restrictedCohomologyEquiv (testObj A) F (n + 1)).symm.trans
    (puncturedBoundaryEquiv x h e F n)

theorem henselianPunctureEquiv_natural (t : F ⟶ G) {n : ℕ}
    (a : Sheaf.H.{u + 1} ((openRestriction A).obj F) (n + 1)) :
    pointMap t x.val (n + 2) (henselianPunctureEquiv x h e F n a) =
      henselianPunctureEquiv x h e G n (Sheaf.H.map ((openRestriction A).map t) (n + 1) a) := by
  let b := (restrictedCohomologyEquiv (testObj A) F (n + 1)).symm a
  have hb : restrictedCohomologyEquiv (testObj A) F (n + 1) b = a :=
    AddEquiv.apply_symm_apply _ _
  have he : openMap t A (n + 1) b =
      (restrictedCohomologyEquiv (testObj A) G (n + 1)).symm
        (Sheaf.H.map ((openRestriction A).map t) (n + 1) a) :=
    (restrictedCohomologyEquiv (testObj A) G (n + 1)).eq_symm_apply.mpr
      ((restrictedCohomologyEquiv_natural (testObj A) t b).trans
        (congrArg (Sheaf.H.map ((openRestriction A).map t) (n + 1)) hb))
  exact (puncturedBoundaryEquiv_natural x h e t b).trans
    (congrArg (puncturedBoundaryEquiv x h e G n) he)

end AlgebraicGeometry.Scheme.Nisnevich
