/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauLower
public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedSpecialization

import StacksFrontier.RingTheory.RegularRing.GlobalDimension

/-! # The lower two symbol maps on a three-dimensional regular germ -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {P Q T : Pair x r}

open DirectSum

open Puncture (Germ)

open Stacks.Chow RingMilnor

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

open Puncture MilnorSupport

variable [IsRegularLocalRing (X.presheaf.stalk x)]

theorem stalk_regular_of_specializes (h : y ⤳ x) :
    IsRegularLocalRing (X.presheaf.stalk y) := by
  have : IsRegularRing (X.presheaf.stalk x) :=
    ((IsLocalRing.isRegularRing_tfae (R := X.presheaf.stalk x)).out 1 3).mp
      (inferInstance : IsRegularLocalRing (X.presheaf.stalk x))
  obtain ⟨p, hp⟩ := exists_fromSpecStalk_eq h
  let : Algebra (X.presheaf.stalk x) (X.presheaf.stalk y) :=
    (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk y) :=
    isLocalization_stalk_of_specializes h p hp
  exact IsRegularLocalRing.of_ringEquiv
    (Localization.algEquiv p.asIdeal.primeCompl (X.presheaf.stalk y)).toRingEquiv

variable [IsIntegral X] [IsNoetherian X] [IsNormal X]

/-- The residue symbols feeding the computation in codimension three. -/
def lowerThree (x : X) [IsRegularLocalRing (X.presheaf.stalk x)] (n : ℕ) :
    LowerSymbols (absolute (symbolsFunctor (n + 3)) X) x 1 n where
  curve y :=
    letI := stalk_regular_of_specializes y.property.1
    Weighted.symbolPoint y.property.2 (n + 1)
  surface z :=
    letI := Branch.dvr (x := x) z
    (codimOneResidueEquiv z.val (n + 2)).symm.toAddMonoidHom
  compatible z y h hv a := by
    have := stalk_regular_of_specializes y.property.1
    exact Weighted.residue_symbolPoint (n := n + 1) y.property.2
      ⟨z.val, h, z.property.2⟩ (.inl hv) a

theorem lowerThree_curve_surjective (n : ℕ) (y : Stratum x 2) :
    Function.Surjective ((lowerThree x n).curve y) := by
  have := stalk_regular_of_specializes y.property.1
  exact Weighted.symbolPoint_surjective y.property.2 (n + 1)

theorem lowerThree_curve_bijective (hX : IsNagataScheme X) (y : Stratum x 2) :
    Function.Bijective ((lowerThree x 0).curve y) := by
  have := stalk_regular_of_specializes y.property.1
  exact Weighted.symbolPoint_low_or_finite_bijective y.property.2 hX (.inl le_rfl)

theorem lowerThree_surface_bijective (n : ℕ) (z : Stratum x 1) :
    Function.Bijective ((lowerThree x n).surface z) := by
  have := Branch.dvr (x := x) z
  exact (codimOneResidueEquiv z.val (n + 2)).symm.bijective

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
