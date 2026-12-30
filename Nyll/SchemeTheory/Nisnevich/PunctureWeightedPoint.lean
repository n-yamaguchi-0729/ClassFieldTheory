/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedPull
public import Nyll.SchemeTheory.Nisnevich.PunctureTransfer
public import Nyll.SchemeTheory.Nisnevich.PunctureKernelChart

/-! # Generation of supported cohomology at regular codimension-two points

The surjection from residue field symbols is defined by the flag class
in the Gersten quotient followed by the puncture boundary. Étale
pullback is surjective already at the level of the punctured germ.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] IsNormal.stalk_normal
attribute [local instance] IsRegularLocalRing.uniqueFactorizationMonoid

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] (hd : coheight x = 2)

local notation "M" n:max => absolute (symbolsFunctor (n + 2)) X
local notation "R" => X.presheaf.stalk x
variable [IsRegularLocalRing (X.presheaf.stalk x)]

namespace Weighted

open LocalConiveau (flagGerm flagGerm_surjective surfaceEquiv surfaceEquiv_flagGerm)

include hd in
theorem germBoundary_surjective (n : ℕ) : Function.Surjective (germBoundary (M n) x 1) := by
  intro z
  obtain ⟨U, hu, a, rfl⟩ := exists_pointClass z
  obtain ⟨P, hI, hN, g, y, c, b, hb⟩ := exists_test_boundary hu a
  have hl : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian (schemeMap P)
  have hn : IsNoetherian P.left := {}
  have ho : IsNormal P.left := isNormal_of_etale (schemeMap P)
  obtain rfl : x = schemeMap P y := c.over.symm
  have hr := stalk_regular (schemeMap P) y
  have he := dim_two_iff.mp (stalk_dimension_two (schemeMap P) y (dim_two_iff.mpr hd))
  let t := restrictAbsoluteIso P (symbolsFunctor (n + 2))
  obtain ⟨d, e⟩ := germPull_surjective P hd he c n (chartGerm t y 1 b)
  exact ⟨d, germBoundary_of_chart t c hu g a b hb d e⟩

/-- A flag of parameters sends a residue field symbol to local cohomology. -/
def flagPoint (a : ParameterFlag (X.presheaf.stalk x)) (n : ℕ) :
    K (X.residueField x) n →+ PointH (M n) x 2 :=
  (germBoundary (M n) x 1).comp (flagGerm hd a n)

theorem flagPoint_surjective (a : ParameterFlag (X.presheaf.stalk x)) (n : ℕ) :
    Function.Surjective (flagPoint hd a n) :=
  (germBoundary_surjective hd n).comp (flagGerm_surjective hd a n)

theorem flagPoint_evaluation {a : ParameterFlag (X.presheaf.stalk x)} (c : FlagChart x a)
    (b : K Γ(X, c.U) n) :
    flagPoint hd a n (RingMilnor.map (X.evaluation c.U x c.h).hom n b) =
      pointClass (M n) x c.h 2 (localBoundary (M n) x c.U 1 (c.weightedCech b)) :=
  (congrArg (germBoundary (M n) x 1) (c.flagGerm_evaluation hd b)).trans
    (germBoundary_germ c.h _)

include hd in
theorem exists_weightedCech (a : ParameterFlag (X.presheaf.stalk x))
    (b : PointH (M n) x 2) :
    ∃ (c : FlagChart x a) (w : K Γ(X, c.U) n),
      pointClass (M n) x c.h 2 (localBoundary (M n) x c.U 1 (c.weightedCech w)) = b := by
  obtain ⟨z, rfl⟩ := flagPoint_surjective hd a n b
  obtain ⟨c, w, rfl⟩ := exists_chart_of_residue _ a z
  exact ⟨c, w, (flagPoint_evaluation hd c w).symm⟩

end Weighted

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
