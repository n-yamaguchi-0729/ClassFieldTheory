/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.HenselianPoint

/-! # Computing at a closed point from its open complement

The complement may be presented by any equal open, in particular the
canonical punctured spectrum of a local ring. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {A : X.Opens} (x : closedPoints X)
    (h : A = punctured {x}) {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

include h in
/-- The local group using any open presentation of the complement. -/
def puncturedClosedEquiv (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    RelH F (le_top : A ≤ ⊤) n ≃+ PointH F x.val n := by
  subst A
  exact closedPointLocalEquiv F x n

theorem puncturedClosedEquiv_natural (t : F ⟶ G) {n : ℕ} (a : RelH F (le_top : A ≤ ⊤) n) :
    pointMap t x.val n (puncturedClosedEquiv x h F n a) =
      puncturedClosedEquiv x h G n (relMap t le_top n a) := by
  subst A
  exact closedPointLocalEquiv_natural t x (n := n) a

variable {R : Type u} [CommRing R] [HenselianLocalRing R] (e : Spec (.of R) ≅ X)

include h e in
/-- Compute the local group from a positive-degree class on the punctured spectrum. -/
def puncturedBoundaryEquiv (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    OpenH F A (n + 1) ≃+ PointH F x.val (n + 2) := by
  subst A
  exact henselianPointEquiv e F x n

theorem puncturedBoundaryEquiv_natural (t : F ⟶ G) {n : ℕ} (a : OpenH F A (n + 1)) :
    pointMap t x.val (n + 2) (puncturedBoundaryEquiv x h e F n a) =
      puncturedBoundaryEquiv x h e G n (openMap t A (n + 1) a) := by
  subst A
  exact henselianPointEquiv_natural e x n t a

end AlgebraicGeometry.Scheme.Nisnevich
