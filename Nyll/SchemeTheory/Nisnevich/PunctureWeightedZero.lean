/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedOrder
public import Nyll.SchemeTheory.Nisnevich.PuncturePoint
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType

import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormZero
import StacksFrontier.AlgebraicGeometry.Curves.NodeStalkCharacterization

/-! # Agreement of the weighted point calculation with the order map in weight two -/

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

namespace Weighted

theorem vanishingDoubleResidues_zero (hX : IsNagataScheme X) (x : X) :
    VanishingDoubleResidues x 0 := by
  intro P _ _ _ y _ _ d a
  have hN := isNagataScheme_of_locallyOfFiniteType (schemeMap P) hX
  have := isNagataRing_stalk_of_isNagataScheme hN y
  exact Gersten.boundary_residues_zero d a

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] (hd : coheight x = 2)
    [IsRegularLocalRing (X.presheaf.stalk x)]

local notation "M" => absolute (symbolsFunctor 2) X
local notation "R" => X.presheaf.stalk x

theorem intEquiv_pointEquiv (hX : IsNagataScheme X) (b : PointH (M) x 2) :
    intEquiv (X.residueField x) (pointEquiv hd (vanishingDoubleResidues_zero hX x) b) =
      pointOrder hd b := by
  have := isNagataRing_stalk_of_isNagataScheme hX x
  obtain ⟨a, rfl⟩ := germBoundary_surjective hd 0 b
  obtain ⟨c, rfl⟩ := forgetPairs_surjective hd (M) 0 a
  rw [pointEquiv_forgetPairs, pointOrder_boundary, germOrder_forgetPairs]
  change intEquiv (IsLocalRing.ResidueField (R))
    (Gersten.boundary (dim_two_iff.mpr hd) 0 (stalkDivisorEquiv x 0 (branchValues hd 0 c))) = _
  rw [Gersten.boundary_eq_finsum, AddEquiv.map_finsum, cycle_eq_finsum]
  exact finsum_congr fun p => Gersten.intEquiv_boundaryAt (dim_two_iff.mpr hd) p
    (stalkDivisorEquiv x 0 (branchValues hd 0 c) p)

end Weighted

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
