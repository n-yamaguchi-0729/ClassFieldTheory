/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedVanishing

/-! # Computation of the weighted point isomorphism by iterated residues -/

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

open Stacks.Chow

variable (h : VanishingDoubleResidues x n)

theorem pointEquiv_classPoint (z : Gersten.Residues (X.presheaf.stalk x) n) :
    pointEquiv hd h (classPoint hd n (QuotientAddGroup.mk z)) =
      Gersten.boundary (dim_two_iff.mpr hd) n z := by
  let d := dim_two_iff.mpr hd
  let f := (nonempty_parameterFlag d).some
  obtain ⟨a, b, rfl⟩ := Gersten.exists_residues_add_single f d z
  have he : QuotientAddGroup.mk (Gersten.residues (R) n a) =
      (0 : Gersten.Classes (R) n) := (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩
  rw [QuotientAddGroup.mk_add, he, zero_add, ← Gersten.flagClass_regularBoundary,
    map_add, h.base hd, zero_add, Gersten.boundary_single_parameterFlag]
  exact (AddEquiv.ofBijective _ (flagPoint_bijective hd h f)).symm_apply_apply _

theorem pointEquiv_forgetPairs (c : PairGerm (M n) x 1) :
    pointEquiv hd h (germBoundary (M n) x 1 (forgetPairs (M n) x 1 c)) =
      Gersten.boundary (dim_two_iff.mpr hd) n (stalkDivisorEquiv x n (branchValues hd n c)) := by
  refine Eq.trans ?_ (pointEquiv_classPoint hd h _)
  exact congrArg (pointEquiv hd h) (congrArg (germBoundary (M n) x 1)
    ((LocalConiveau.surfaceEquiv hd n).eq_symm_apply.mpr (surfaceEquiv_forgetPairs hd c)))

theorem pointEquiv_flagPoint (a : ParameterFlag (X.presheaf.stalk x))
    (z : K (X.residueField x) n) : pointEquiv hd h (flagPoint hd a n z) = z := by
  obtain ⟨b, rfl⟩ := Gersten.regularBoundary_surjective a n z
  refine (congrArg (fun v => pointEquiv hd h (classPoint hd n v))
    (Gersten.flagClass_regularBoundary a n b)).trans ?_
  exact (pointEquiv_classPoint hd h _).trans
    (Gersten.boundary_single_parameterFlag (dim_two_iff.mpr hd) a b)

theorem pointEquiv_symm (a : ParameterFlag (X.presheaf.stalk x))
    (z : K (X.residueField x) n) : (pointEquiv hd h).symm z = flagPoint hd a n z :=
  (pointEquiv hd h).symm_apply_eq.mpr (pointEquiv_flagPoint hd h a z).symm

theorem pointEquiv_residue (p : HeightOnePrime (X.presheaf.stalk x))
    (a : PointH (M n) (pointOfHeightOnePrime p) 1) :
    pointEquiv hd h (LocalConiveau.residue (r := 1) hd
      (heightOnePrimeEquivCoheightOneGenerization x p) (M n) 1 a) =
      Gersten.boundaryAt (dim_two_iff.mpr hd) p n (primeMilnor p n a) :=
  (congrArg (pointEquiv hd h) (classPoint_single hd p a).symm).trans
    ((pointEquiv_classPoint hd h _).trans (Gersten.boundary_single _ _ _))

theorem pointEquiv_residue_tame (p : HeightOnePrime (X.presheaf.stalk x))
    [IsDiscreteValuationRing (X.presheaf.stalk x ⧸ p.val.asIdeal)]
    (a : PointH (M n) (pointOfHeightOnePrime p) 1) :
    pointEquiv hd h (LocalConiveau.residue (r := 1) hd
      (heightOnePrimeEquivCoheightOneGenerization x p) (M n) 1 a) =
      RingMilnor.map (Gersten.branchResidueEquiv p).symm.toRingHom n
        (tameResidue ((R) ⧸ p.val.asIdeal) (Kappa p) n (primeMilnor p n a)) :=
  (pointEquiv_residue hd h p a).trans (Gersten.boundaryAt_of_dvr _ _ _)

end Weighted

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
