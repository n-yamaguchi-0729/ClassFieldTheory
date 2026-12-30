/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.HenselianBoundary
public import Nyll.SchemeTheory.Nisnevich.ClosedCoefficients

/-! # Local cohomology at a henselian closed point

Equation (8) of Kerz, *Ideles in higher dimension*. In degree at least
two the local group at the closed point is the cohomology of the
punctured spectrum in the preceding degree. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

/-- The closed point of the spectrum of a local ring. -/
def closedPointOfLocal (R : Type u) [CommRing R] [IsLocalRing R] :
    closedPoints (Spec (.of R)) :=
  ⟨IsLocalRing.closedPoint R,
    mem_closedPoints_iff.mpr (IsLocalRing.isClosed_singleton_closedPoint R)⟩

variable {X : Scheme.{u}} {R : Type u} [CommRing R] [HenselianLocalRing R]
    (e : Spec (.of R) ≅ X)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (x : closedPoints X) (n : ℕ)

/-- The connecting morphism from the punctured scheme into local cohomology. -/
def closedPointBoundary :
    OpenH F (punctured {x}) n →+ PointH F x.val (n + 1) :=
  (closedPointLocalEquiv F x (n + 1)).toAddMonoidHom.comp
    (relBoundary F (le_top : punctured {x} ≤ ⊤) n)

include e in
theorem closedPointBoundary_surjective_of_henselian :
    Function.Surjective (closedPointBoundary F x n) :=
  (closedPointLocalEquiv F x (n + 1)).surjective.comp
    (relBoundary_surjective_of_henselian (e ≪≫ X.topIso.symm) F (le_top : punctured {x} ≤ ⊤) n)

include e in
/-- The local group in degree `n + 2` from the punctured open. -/
def henselianPointEquiv : OpenH F (punctured {x}) (n + 1) ≃+ PointH F x.val (n + 2) :=
  (henselianBoundaryEquiv (e ≪≫ X.topIso.symm) F (le_top : punctured {x} ≤ ⊤) n).trans
    (closedPointLocalEquiv F x (n + 2))

theorem henselianPointEquiv_apply (a : OpenH F (punctured {x}) (n + 1)) :
    henselianPointEquiv e F x n a = closedPointBoundary F x (n + 1) a := rfl

variable {F} {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

theorem closedPointBoundary_natural (t : F ⟶ G) (a : OpenH F (punctured {x}) n) :
    pointMap t x.val (n + 1) (closedPointBoundary F x n a) =
      closedPointBoundary G x n (openMap t (punctured {x}) n a) :=
  (closedPointLocalEquiv_natural t x (n := n + 1)
    (relBoundary F (le_top : punctured {x} ≤ ⊤) n a)).trans
      (congrArg (closedPointLocalEquiv G x (n + 1))
        (relMap_relBoundary t (le_top : punctured {x} ≤ ⊤) a))

theorem henselianPointEquiv_natural (t : F ⟶ G) (a : OpenH F (punctured {x}) (n + 1)) :
    pointMap t x.val (n + 2) (henselianPointEquiv e F x n a) =
      henselianPointEquiv e G x n (openMap t (punctured {x}) (n + 1) a) :=
  closedPointBoundary_natural x (n + 1) t a

end AlgebraicGeometry.Scheme.Nisnevich
