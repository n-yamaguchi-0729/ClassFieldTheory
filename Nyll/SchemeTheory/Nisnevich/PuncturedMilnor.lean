/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PuncturedCoefficients
public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceRestriction

/-! # Localization at a henselian closed point with ring-valued input

This form of the localization isomorphism computes the coefficients
on the punctured scheme itself. For relative coefficients the modulus
on that scheme is the inverse image of the original closed subscheme. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U : X.Opens} (x : closedPoints X)
    (h : U = punctured {x}) {R : Type u} [CommRing R] [HenselianLocalRing R]
    (e : Spec (.of R) ≅ X) (A : CommRingCat.{u} ⥤ AddCommGrpCat.{u})
    {I J : X.IdealSheafData} {n : ℕ}

include h e in
/-- Point cohomology for the absolute coefficient functor. -/
def henselianAbsolutePunctureEquiv (n : ℕ) :
    PointH (absolute A X) x.val (n + 2) ≃+ Sheaf.H.{u + 1} (absolute A U.toScheme) (n + 1) :=
  puncturedCoefficientEquiv x h e (F := absolute A X) (A := absolute A U.toScheme)
    (restrictAbsoluteIso (testObj U) A) n

include h e in
/-- Point cohomology for the kernel of reduction, with its restricted ideal. -/
def henselianRelativePunctureEquiv (I : X.IdealSheafData) (n : ℕ) :
    PointH (relative A I) x.val (n + 2) ≃+
      Sheaf.H.{u + 1} (relative A (I.comap U.ι)) (n + 1) :=
  puncturedCoefficientEquiv x h e (F := relative A I) (A := relative A (I.comap U.ι))
    (restrictRelativeIso (testObj U) A I) n

theorem henselianAbsolutePunctureEquiv_apply (a : PointH (absolute A X) x.val (n + 2)) :
    henselianAbsolutePunctureEquiv x h e A n a =
      Sheaf.H.map (restrictAbsoluteIso (testObj U) A).hom (n + 1)
        ((henselianPunctureEquiv x h e (absolute A X) n).symm a) := rfl

theorem henselianRelativePunctureEquiv_apply (a : PointH (relative A I) x.val (n + 2)) :
    henselianRelativePunctureEquiv x h e A I n a =
      Sheaf.H.map (restrictRelativeIso (testObj U) A I).hom (n + 1)
        ((henselianPunctureEquiv x h e (relative A I) n).symm a) := rfl

theorem henselianRelativePunctureEquiv_relax (i : I ≤ J)
    (a : PointH (relative A I) x.val (n + 2)) :
    henselianRelativePunctureEquiv x h e A J n (pointMap (relax A i) x.val (n + 2) a) =
      Sheaf.H.map (relax A (IdealSheafData.comap_mono U.ι i)) (n + 1)
        (henselianRelativePunctureEquiv x h e A I n a) :=
  puncturedCoefficientEquiv_natural x h e
    (F := relative A I) (A := relative A (I.comap U.ι))
    (G := relative A J) (B := relative A (J.comap U.ι))
    (restrictRelativeIso (testObj U) A I) (restrictRelativeIso (testObj U) A J)
    (relax A i) (relax A (IdealSheafData.comap_mono U.ι i))
    (restrictRelativeIso_relax (testObj U) A i) a

theorem henselianRelativePunctureEquiv_inclusion
    (a : PointH (relative A I) x.val (n + 2)) :
    henselianAbsolutePunctureEquiv x h e A n
      (pointMap (kernel.ι (reduce A I)) x.val (n + 2) a) =
        Sheaf.H.map (kernel.ι (reduce A (I.comap U.ι))) (n + 1)
          (henselianRelativePunctureEquiv x h e A I n a) :=
  puncturedCoefficientEquiv_natural x h e
    (F := relative A I) (A := relative A (I.comap U.ι))
    (G := absolute A X) (B := absolute A U.toScheme)
    (restrictRelativeIso (testObj U) A I) (restrictAbsoluteIso (testObj U) A)
    (kernel.ι (reduce A I)) (kernel.ι (reduce A (I.comap U.ι)))
    (restrictRelativeIso_ι (testObj U) A I).symm a

end AlgebraicGeometry.Scheme.Nisnevich
