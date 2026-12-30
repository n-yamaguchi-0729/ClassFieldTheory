/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SliceCohomology
public import Nyll.SchemeTheory.Nisnevich.OpenCoefficients

/-! # Cohomology of a test object from the restricted sheaf -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CategoryTheory.Sheaf.Support
open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} (P : X.Etale)
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

/-- The terminal object of the test scheme viewed in the ambient site. -/
def ambientTerminalIso :
    (smallEtaleCompose P.hom).obj (testObj (⊤ : P.left.Opens)) ≅ P :=
  MorphismProperty.Over.isoMk P.left.topIso rfl

/-- Ambient cohomology on the test object agrees with global cohomology
of the restricted sheaf on its small Nisnevich site. -/
def restrictedCohomologyEquiv
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    cohomology P F n ≃+ Sheaf.H.{u + 1} ((restrictSheaf P).obj F) n :=
  (AddEquiv.ofBijective _ (pull_bijective
    ((free X.smallNisnevichTopology).map (ambientTerminalIso P).hom) F n)).trans
    ((sliceCohomologyEquiv P (testObj ⊤) F n).trans (openTopEquiv _ n))

theorem restrictedCohomologyEquiv_apply (a : cohomology P F n) :
    restrictedCohomologyEquiv P F n a =
      openTopEquiv _ n (sliceCohomologyEquiv P (testObj ⊤) F n
        (res F (ambientTerminalIso P).hom n a)) := rfl

theorem restrictedCohomologyEquiv_natural (t : F ⟶ G) (a : cohomology P F n) :
    restrictedCohomologyEquiv P G n (coeff _ t n a) =
      Sheaf.H.map ((restrictSheaf P).map t) n (restrictedCohomologyEquiv P F n a) := by
  rw [restrictedCohomologyEquiv_apply, restrictedCohomologyEquiv_apply,
    openTopEquiv_natural, res, ← coeff_pull, sliceCohomologyEquiv_natural]
  rfl

end AlgebraicGeometry.Scheme.Nisnevich
