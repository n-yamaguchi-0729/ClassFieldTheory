/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedPoint

/-! # The kernel of the flag map on a regular surface germ

Vanishing in local cohomology can be tested on an affine pointed étale
neighbourhood. There the test is membership in the image of Milnor
residues at the height-one primes of the new local ring. -/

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

section

variable (P : X.Etale) [IsIntegral P.left] [IsNoetherian P.left] [IsNormal P.left]
    {y : P.left} [IsRegularLocalRing (P.left.presheaf.stalk y)]
    (c : PointExcision (schemeMap P) x y)

/-- Algebraic class of a flag pulled to a pointed chart, with its residue field coefficient. -/
def chartFlagClass (a : ParameterFlag (X.presheaf.stalk x)) (n : ℕ) :
    K (X.residueField x) n →+ Gersten.Classes (P.left.presheaf.stalk y) n := by
  obtain rfl : x = schemeMap P y := c.over.symm
  exact (Gersten.flagClass (pullFlag (schemeMap P) y (dim_two_iff.mpr hd) a) n).comp
    (RingMilnor.map ((schemeMap P).residueFieldMap y).hom n)

theorem surfaceEquiv_germPull_flagGerm (he : coheight y = 2)
    (a : ParameterFlag (X.presheaf.stalk x)) (b : K (X.residueField x) n) :
    surfaceEquiv he n (germPull (restrictAbsoluteIso P (symbolsFunctor (n + 2))) c 1
      (flagGerm hd a n b)) = chartFlagClass hd P c a n b := by
  obtain rfl : x = schemeMap P y := c.over.symm
  rw [germPull_flagGerm P hd he c, surfaceEquiv_flagGerm]
  rfl

theorem flagPoint_zero_of_chart (a : ParameterFlag (X.presheaf.stalk x))
    (b : K (X.residueField x) n) (h : chartFlagClass hd P c a n b = 0) :
    flagPoint hd a n b = 0 := by
  obtain rfl : x = schemeMap P y := c.over.symm
  have he := dim_two_iff.mp (stalk_dimension_two (schemeMap P) y (dim_two_iff.mpr hd))
  apply germBoundary_zero_of_germPull_eq_zero (restrictAbsoluteIso P (symbolsFunctor (n + 2)))
    c (flagGerm hd a n b)
  apply (surfaceEquiv he n).injective
  rw [surfaceEquiv_germPull_flagGerm hd P c he, h, map_zero]

end

theorem flagPoint_eq_zero_iff (a : ParameterFlag (X.presheaf.stalk x))
    (b : K (X.residueField x) n) :
    flagPoint hd a n b = 0 ↔
      ∃ (P : X.Etale) (_ : IsAffine P.left) (_ : IsIntegral P.left) (_ : IsNoetherian P.left)
        (_ : IsNormal P.left) (y : P.left) (_ : IsRegularLocalRing (P.left.presheaf.stalk y))
        (c : PointExcision (schemeMap P) x y), chartFlagClass hd P c a n b = 0 := by
  constructor
  · intro h
    obtain ⟨P, hA, hI, hN, hO, y, c, e⟩ :=
      exists_affine_chart_of_germBoundary_eq_zero (flagGerm hd a n b) h
    obtain rfl : x = schemeMap P y := c.over.symm
    have hr := stalk_regular (schemeMap P) y
    have he := dim_two_iff.mp (stalk_dimension_two (schemeMap P) y (dim_two_iff.mpr hd))
    refine ⟨P, hA, hI, hN, hO, y, hr, c, ?_⟩
    rw [← surfaceEquiv_germPull_flagGerm hd P c he, e, map_zero]
  · rintro ⟨P, _, _, _, _, y, _, c, h⟩
    exact flagPoint_zero_of_chart hd P c a b h

end Weighted

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
