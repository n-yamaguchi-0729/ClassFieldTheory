/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedFinite
public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenSection

/-! # From coniveau to geometric residues at a regular surface germ

For a regular branch, the identity uses the parameter-independent
symbol map, with no norm hypothesis. On arbitrary branches it follows
in weights two and three by the normalized one-dimensional formula.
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

variable [IsRegularLocalRing (X.presheaf.stalk x)] (p : HeightOnePrime (X.presheaf.stalk x))

local notation "q" => heightOnePrimeEquivCoheightOneGenerization x p

open LocalConiveau (milnorResidue primeImmediate closureStalk)

local notation "y" => pointOfHeightOnePrime p
local notation "H" => primeImmediate hd p
local notation "d" => dim_two_iff.mpr hd

theorem residue_regular_prime [IsDiscreteValuationRing (X.presheaf.stalk x ⧸ p.val.asIdeal)]
    (a : PointH (M n) (y) 1) :
    letI : IsDiscreteValuationRing (X.presheaf.stalk (y)) := Branch.dvr (q)
    LocalConiveau.residue (r := 1) hd (q) (M n) 1 a =
      symbolPoint hd n (milnorResidue (H) n (codimOneResidueEquiv (y) (n + 1) a)) := by
  let : IsDiscreteValuationRing (X.presheaf.stalk (y)) := Branch.dvr (q)
  have hr : IsRegularLocalRing.RegularSection p.val.asIdeal 1 := by
    rw [IsRegularLocalRing.RegularSection, Nat.cast_one]
    exact ((isDiscreteValuationRing_tfae ((R) ⧸ p.val.asIdeal)).out 1 3).mp
      (show ∃ _ : IsDomain ((R) ⧸ p.val.asIdeal), IsDiscreteValuationRing ((R) ⧸ p.val.asIdeal)
        from ⟨inferInstance, inferInstance⟩)
  obtain ⟨f, hf⟩ := Gersten.exists_flag_of_regularSection (d) hr
  have he : f.branch = p := Subtype.ext (PrimeSpectrum.ext hf)
  have hb := LocalConiveau.milnorResidue_prime hd p (Or.inl inferInstance)
    (codimOneResidueEquiv (y) (n + 1) a)
  refine Eq.trans ?_ (congrArg (symbolPoint hd n) hb.symm)
  clear hb
  subst p
  refine (residue_eq_symbolPoint hd f a).trans ?_
  exact congrArg (symbolPoint hd n)
    ((Gersten.boundary_single_parameterFlag (dim_two_iff.mpr hd) f _).symm.trans
      (Gersten.boundary_single _ _ _))

theorem residue_low_prime (hX : IsNagataScheme X) (hn : n ≤ 1)
    (a : PointH (M n) (y) 1) :
    letI : IsDiscreteValuationRing (X.presheaf.stalk (y)) := Branch.dvr (q)
    LocalConiveau.residue (r := 1) hd (q) (M n) 1 a =
      symbolPoint hd n (milnorResidue (H) n (codimOneResidueEquiv (y) (n + 1) a)) := by
  let : IsDiscreteValuationRing (X.presheaf.stalk (y)) := Branch.dvr (q)
  let hv := vanishingDoubleResidues_low_or_finite (x := x) hX (Or.inl hn)
  apply (pointEquiv hd hv).injective
  exact (pointEquiv_residue hd hv p a).trans
    ((LocalConiveau.milnorResidue_prime_low hd p hn
      (codimOneResidueEquiv (y) (n + 1) a)).symm.trans (pointEquiv_symbolPoint hd hv _).symm)

end Weighted

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
