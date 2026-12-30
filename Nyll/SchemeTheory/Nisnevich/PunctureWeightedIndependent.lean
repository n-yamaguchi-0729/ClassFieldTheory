/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedResidue
public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedKernel
public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenFlagIndependent

/-! # Canonical residue-field symbols at a regular point of codimension two -/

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

theorem flagGerm_eq (f g : ParameterFlag (X.presheaf.stalk x)) (n : ℕ) :
    flagGerm hd f n = flagGerm hd g n :=
  congrArg ((surfaceEquiv hd n).symm.toAddMonoidHom.comp)
    (Gersten.flagClass_eq f g (dim_two_iff.mpr hd) n)

theorem flagPoint_eq (f g : ParameterFlag (X.presheaf.stalk x)) (n : ℕ) :
    flagPoint hd f n = flagPoint hd g n :=
  congrArg ((germBoundary (M n) x 1).comp) (flagGerm_eq hd f g n)

/-- The parameter-independent map from residue-field symbols. -/
def symbolPoint (n : ℕ) : K (X.residueField x) n →+ PointH (M n) x 2 :=
  flagPoint hd (nonempty_parameterFlag (dim_two_iff.mpr hd)).some n

theorem symbolPoint_eq (f : ParameterFlag (X.presheaf.stalk x)) (n : ℕ) :
    symbolPoint hd n = flagPoint hd f n := flagPoint_eq hd _ f n

theorem symbolPoint_surjective (n : ℕ) : Function.Surjective (symbolPoint hd n) :=
  flagPoint_surjective hd _ n

theorem symbolPoint_evaluation {f : ParameterFlag (X.presheaf.stalk x)}
    (c : FlagChart x f) (b : K Γ(X, c.U) n) :
    symbolPoint hd n (RingMilnor.map (X.evaluation c.U x c.h).hom n b) =
      pointClass (M n) x c.h 2 (localBoundary (M n) x c.U 1 (c.weightedCech b)) := by
  rw [symbolPoint_eq hd f, flagPoint_evaluation]

open Stacks.Chow in
theorem residue_eq_symbolPoint (f : ParameterFlag (X.presheaf.stalk x))
    (a : PointH (M n) (pointOfHeightOnePrime f.branch) 1) :
    LocalConiveau.residue (r := 1) hd (heightOnePrimeEquivCoheightOneGenerization x f.branch)
      (M n) 1 a = symbolPoint hd n (Gersten.regularBoundary f n (primeMilnor f.branch n a)) :=
  (residue_parameterFlag hd f a).trans (DFunLike.congr_fun (symbolPoint_eq hd f n).symm _)

end Weighted

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
