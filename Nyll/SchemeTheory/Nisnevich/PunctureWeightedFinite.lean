/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedOrder
public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedIndependent
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauPrimeResidue

import StacksFrontier.AlgebraicGeometry.Curves.NodeStalkCharacterization
import Nyll.SchemeTheory.Nisnevich.MilnorGerstenFinite

/-! # Purity in weights two and three and at points of finite residue field -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open RingMilnor RingMilnor.Surface MilnorSupport Stacks.Chow

attribute [local instance] IsNormal.stalk_normal
attribute [local instance] IsRegularLocalRing.uniqueFactorizationMonoid

namespace Weighted

theorem vanishingDoubleResidues_low_or_finite (hX : IsNagataScheme X)
    (h : n ≤ 1 ∨ Finite (X.residueField x)) : VanishingDoubleResidues x n := by
  intro P _ _ _ y _ c d a
  have hN := isNagataScheme_of_locallyOfFiniteType (schemeMap P) hX
  have := isNagataRing_stalk_of_isNagataScheme hN y
  refine Gersten.boundary_residues_of_low_or_finite d n (h.imp_right ?_) a
  intro hf
  obtain rfl : x = schemeMap P y := c.over.symm
  exact Finite.of_surjective ((schemeMap P).residueFieldMap y).hom
    (residue_bijective_of_unique (schemeMap P) c.over c.unique).surjective

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] (hd : coheight x = 2)
    [IsRegularLocalRing (X.presheaf.stalk x)]

local notation "M" n:max => absolute (symbolsFunctor (n + 2)) X

theorem pointEquiv_symbolPoint (h : VanishingDoubleResidues x n)
    (a : K (X.residueField x) n) : pointEquiv hd h (symbolPoint hd n a) = a :=
  pointEquiv_flagPoint hd h _ a

theorem symbolPoint_low_or_finite_bijective (hX : IsNagataScheme X)
    (h : n ≤ 1 ∨ Finite (X.residueField x)) :
    Function.Bijective (symbolPoint hd n) :=
  flagPoint_bijective hd (vanishingDoubleResidues_low_or_finite hX h) _

/-- Purity in low weights and at points with finite residue field. -/
def lowOrFiniteEquiv (hX : IsNagataScheme X) (h : n ≤ 1 ∨ Finite (X.residueField x)) :
    PointH (M n) x 2 ≃+ K (X.residueField x) n :=
  pointEquiv hd (vanishingDoubleResidues_low_or_finite hX h)

/-- Purity for weight three at an arbitrary regular point of codimension two. -/
def weightThreeEquiv (hX : IsNagataScheme X) :
    PointH (absolute (symbolsFunctor 3) X) x 2 ≃+ K (X.residueField x) 1 :=
  lowOrFiniteEquiv hd hX (.inl le_rfl)

/-- Purity in every weight at a regular point with finite residue field. -/
def finiteEquiv (hX : IsNagataScheme X) [Finite (X.residueField x)] (n : ℕ) :
    PointH (M n) x 2 ≃+ K (X.residueField x) n :=
  lowOrFiniteEquiv hd hX (.inr inferInstance)

theorem lowOrFiniteEquiv_symm (hX : IsNagataScheme X) (h : n ≤ 1 ∨ Finite (X.residueField x))
    (a : K (X.residueField x) n) :
    (lowOrFiniteEquiv hd hX h).symm a = symbolPoint hd n a :=
  (pointEquiv hd _).symm_apply_eq.mpr (pointEquiv_symbolPoint hd _ a).symm

end Weighted

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
