/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.ExtCoefficients
public import Nyll.SchemeTheory.Nisnevich.OpenCohomology

/-! # Naturality in the coefficient sheaf for pairs of open subschemes -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}}
    {F G L : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} (t : F ⟶ G) {n : ℕ}
variable {A B U V : X.Opens}

/-- Change the sheaf in the cohomology of an open. -/
def openMap (U : X.Opens) (n : ℕ) : OpenH F U n →+ OpenH G U n :=
  coeff _ t n

/-- Change the sheaf in the cohomology of an open with closed support. -/
def relMap (h : A ≤ U) (n : ℕ) : RelH F h n →+ RelH G h n :=
  coeff _ t n

theorem relMap_id (h : A ≤ U) (a : RelH F h n) : relMap (𝟙 F) h n a = a :=
  coeff_id a

theorem relMap_comp (s : G ⟶ L) (h : A ≤ U) (a : RelH F h n) :
    relMap (t ≫ s) h n a = relMap s h n (relMap t h n a) :=
  coeff_comp t s a

theorem openMap_openRes (h : U ≤ V) (a : OpenH F V n) :
    openMap t U n (openRes F h n a) = openRes G h n (openMap t V n a) :=
  coeff_pull ((free _).map (testMap h)) t a

theorem relMap_relRes (h : A ≤ U) (k : B ≤ V) (i : A ≤ B) (j : U ≤ V) (a : RelH F k n) :
    relMap t h n (relRes F h k i j n a) = relRes G h k i j n (relMap t k n a) :=
  coeff_pull (pairMap _ (testMap h) (testMap k) (testMap i) (testMap j)
    (by rw [testMap_comp, testMap_comp])) t a

theorem openMap_relForget (h : A ≤ U) (a : RelH F h n) :
    openMap t U n (relForget F h n a) = relForget G h n (relMap t h n a) :=
  coeff_pull (quotient _ (testMap h)) t a

theorem relMap_relBoundary (h : A ≤ U) (a : OpenH F A n) :
    relMap t h (n + 1) (relBoundary F h n a) = relBoundary G h n (openMap t A n a) :=
  coeff_connecting (testMap h) t a

theorem openTopEquiv_natural (a : OpenH F ⊤ n) :
    Sheaf.H.map t n (openTopEquiv F n a) = openTopEquiv G n (openMap t ⊤ n a) :=
  coeff_globalEquiv_symm (terminal_open X) t a

end AlgebraicGeometry.Scheme.Nisnevich
