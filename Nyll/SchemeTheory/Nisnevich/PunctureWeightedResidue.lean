/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedPoint

/-! # The coniveau residue at codimension two in arbitrary weight

The local residue is represented in the Gersten quotient by a single
prime. In particular the residue along the regular branch of a flag is
the tame boundary on that branch followed by the flag map.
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

namespace Weighted

open Stacks.Chow

open LocalConiveau (flagGerm surfaceEquiv surfaceEquiv_flagGerm)

variable (p : HeightOnePrime (X.presheaf.stalk x))

local notation "q" => heightOnePrimeEquivCoheightOneGenerization x p

/-- Cohomology at a prime in the coordinates of the local ring at `x`. -/
def primeMilnor (n : ℕ) :
    PointH (M n) (pointOfHeightOnePrime p) 1 ≃+ K (Kappa p) (n + 1) :=
  letI : IsDiscreteValuationRing (X.presheaf.stalk (pointOfHeightOnePrime p)) := Branch.dvr (q)
  (codimOneResidueEquiv (pointOfHeightOnePrime p) (n + 1)).trans (stalkBranchEquiv x p n)

open Classical in
theorem branchValues_includeBranch (z : Branch x) (a : PointH (M n) z.val 1) :
    letI := z.dvr
    branchValues hd n (includeBranch hd z (M n) 1 a) =
      DirectSum.of (fun p : Branch x => K (X.residueField p.val) (n + 1)) z
        (codimOneResidueEquiv z.val (n + 1) a) := by
  let := z.dvr
  apply DFinsupp.ext
  intro u
  by_cases h : u = z
  · subst u
    rw [branchValues_apply, component_includeBranch, DirectSum.of_eq_same]
  · rw [branchValues_apply, component_includeBranch_other hd z h, map_zero,
      DirectSum.of_eq_of_ne _ _ _ h]

theorem surfaceEquiv_includeBranch (a : PointH (M n) (pointOfHeightOnePrime p) 1) :
    surfaceEquiv hd n (forgetPairs (M n) x 1 (includeBranch hd (q) (M n) 1 a)) =
      QuotientAddGroup.mk (Gersten.single p n (primeMilnor p n a)) := by
  classical
  let := Branch.dvr (q)
  refine (surfaceEquiv_forgetPairs hd (includeBranch hd (q) (M n) 1 a)).trans ?_
  exact congrArg QuotientAddGroup.mk
    ((congrArg (stalkDivisorEquiv x n) (branchValues_includeBranch hd (q) a)).trans
      (stalkDivisorEquiv_of x p n _))

/-- The map from the algebraic Gersten quotient to Nisnevich cohomology. -/
def classPoint (n : ℕ) : Gersten.Classes (R) n →+ PointH (M n) x 2 :=
  (germBoundary (M n) x 1).comp (surfaceEquiv hd n).symm.toAddMonoidHom

theorem classPoint_single (a : PointH (M n) (pointOfHeightOnePrime p) 1) :
    classPoint hd n (QuotientAddGroup.mk (Gersten.single p n (primeMilnor p n a))) =
      LocalConiveau.residue (r := 1) hd (q) (M n) 1 a := by
  refine (congrArg (classPoint hd n) (surfaceEquiv_includeBranch hd p a).symm).trans ?_
  exact (congrArg (germBoundary (M n) x 1) ((surfaceEquiv hd n).symm_apply_apply _)).trans
    (LocalConiveau.residue_includeBranch hd (q) a).symm

variable [IsRegularLocalRing (X.presheaf.stalk x)]

theorem classPoint_surjective (n : ℕ) : Function.Surjective (classPoint hd n) :=
  (germBoundary_surjective hd n).comp (surfaceEquiv hd n).symm.surjective

theorem classPoint_flagClass (f : ParameterFlag (X.presheaf.stalk x))
    (z : K (X.residueField x) n) :
    classPoint hd n (Gersten.flagClass f n z) = flagPoint hd f n z := rfl

theorem residue_parameterFlag (f : ParameterFlag (X.presheaf.stalk x))
    (a : PointH (M n) (pointOfHeightOnePrime f.branch) 1) :
    LocalConiveau.residue (r := 1) hd (heightOnePrimeEquivCoheightOneGenerization x f.branch)
      (M n) 1 a = flagPoint hd f n (Gersten.regularBoundary f n (primeMilnor f.branch n a)) :=
  (classPoint_single hd f.branch a).symm.trans
    ((congrArg (classPoint hd n) (Gersten.flagClass_regularBoundary f n _).symm).trans
      (classPoint_flagClass hd f _))

end Weighted

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
