/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauBranches
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSurface

/-! # Weighted Milnor cohomology on a puncture in branch coordinates -/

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

open LocalConiveau (surfaceEquiv)

/-- Coordinates of a supported class in terms of the residue fields of branches. -/
def branchValues (n : ℕ) : PairGerm (M n) x 1 ≃+ StalkDivisors x n :=
  (branchEquiv hd (M n) 1).symm.trans (LocalConiveau.divisorEquiv x n)

theorem branchValues_apply (c : PairGerm (M n) x 1) (p : Branch x) :
    letI := p.dvr
    branchValues hd n c p = codimOneResidueEquiv p.val (n + 1) (component p hd (M n) 1 c) := by
  let := p.dvr
  exact congrArg (codimOneResidueEquiv p.val (n + 1)) (branchEquiv_symm_apply hd c p)

theorem surfaceEquiv_forgetPairs (c : PairGerm (M n) x 1) :
    surfaceEquiv hd n (forgetPairs (M n) x 1 c) =
      QuotientAddGroup.mk (stalkDivisorEquiv x n (branchValues hd n c)) :=
  (congrArg (surfaceEquiv hd n) (LocalConiveau.termsToGerm_branchEquiv hd c).symm).trans
    (LocalConiveau.surfaceEquiv_termsToGerm hd ((branchEquiv hd (M n) 1).symm c))

end Weighted

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
