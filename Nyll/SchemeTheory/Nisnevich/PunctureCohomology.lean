/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureResidues
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceExact

/-! # Milnor cohomology on a punctured germ at a regular point

For an arbitrary point of codimension two on a normal integral
noetherian scheme the first Nisnevich cohomology on the punctured
germ is the cokernel of the tame residues of the stalk. If the local
ring is regular this cokernel is canonically the integers. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open scoped DirectSum
open RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] IsNormal.stalk_normal

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] (hd : coheight x = 2)

local notation "M" => absolute (symbolsFunctor 2) X
local notation "R" => X.presheaf.stalk x

omit [IsIntegral X] [IsNoetherian X] [IsNormal X] in
theorem dim_two_iff : ringKrullDim (R) = 2 ↔ coheight x = 2 := by
  rw [ringKrullDim_stalk_eq_coheight]
  rw [show (2 : WithBot ℕ∞) = ↑(2 : ℕ∞) by norm_num, WithBot.coe_eq_coe]

/-- The residue description, without regularity at the centre. -/
def germCokernelEquiv : Germ (M) x 1 ≃+ (Residues (R) ⧸ (residues (R)).range) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective (forgetPairs (M) x 1)
    (forgetPairs_surjective hd (M) 0)).symm.trans
    (QuotientAddGroup.congr _ _ (residueEquiv hd) (residueEquiv_ker hd))

theorem germCokernelEquiv_forgetPairs (c : PairGerm (M) x 1) :
    germCokernelEquiv hd (forgetPairs (M) x 1 c) = QuotientAddGroup.mk (residueEquiv hd c) := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective (forgetPairs (M) x 1)
    (forgetPairs_surjective hd (M) 0)
  exact congrArg (QuotientAddGroup.congr _ _ (residueEquiv hd) (residueEquiv_ker hd))
    (e.symm_apply_apply (QuotientAddGroup.mk c))

variable [IsRegularLocalRing (X.presheaf.stalk x)]

/-- The order isomorphism at a regular codimension-two point. -/
def germOrder : Germ (M) x 1 ≃+ ℤ :=
  (germCokernelEquiv hd).trans (cycleEquiv (dim_two_iff.mpr hd))

theorem germOrder_forgetPairs (c : PairGerm (M) x 1) :
    germOrder hd (forgetPairs (M) x 1 c) = cycle (dim_two_iff.mpr hd) (residueEquiv hd c) := by
  rw [germOrder, AddEquiv.trans_apply, germCokernelEquiv_forgetPairs, cycleEquiv_mk]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
