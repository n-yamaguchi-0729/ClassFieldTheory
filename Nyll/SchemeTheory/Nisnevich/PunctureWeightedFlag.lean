/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedGerm
public import Nyll.SchemeTheory.Nisnevich.PunctureFlag
public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenEtaleResidue

/-! # A Čech representative of the Milnor class attached to a parameter flag -/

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

variable [IsIntegral X] [IsNoetherian X]

local notation "M" n:max => absolute (symbolsFunctor (n + 2)) X
local notation "R" => X.presheaf.stalk x

open Stacks.Chow

namespace FlagChart

open Weighted (branchValues branchValues_apply)
open LocalConiveau (surfaceEquiv flagGerm)

variable {a : ParameterFlag (X.presheaf.stalk x)} (c : FlagChart x a)

/-- The two parameters with a Milnor class on their common domain as coefficient. -/
def weightedCech (b : K Γ(X, c.U) n) : OpenH (M n) (c.U ⊓ awayPoint x) 1 :=
  binaryCech c.t_le c.s_le c.cover.ge (M n)
    (milnorOpenSection c.overlap (n + 2) (c.weightedSymbol b))

/-- The corresponding local class supported on the first parameter divisor. -/
def weightedSupport (b : K Γ(X, c.U) n) : PairGerm (M n) x 1 :=
  pairClass (M n) c.flagPair 1 (pairCech (P := c.flagPair) c.s_le c.cover.ge (M n)
    (milnorOpenSection c.overlap (n + 2) (c.weightedSymbol b)))

theorem forget_weightedSupport (b : K Γ(X, c.U) n) :
    forgetPairs (M n) x 1 (c.weightedSupport b) = germ (M n) x c.h 1 (c.weightedCech b) :=
  forgetPairs_pairCech (P := c.flagPair) (F := M n) c.s_le c.cover.ge
    (milnorOpenSection c.overlap (n + 2) (c.weightedSymbol b))

variable [IsNormal X] (hd : coheight x = 2)

local notation "q" => heightOnePrimeEquivCoheightOneGenerization x a.branch

theorem weightedSupport_branch (b : K Γ(X, c.U) n) :
    let : IsDiscreteValuationRing (X.presheaf.stalk (pointOfHeightOnePrime a.branch)) :=
      Branch.dvr (q)
    branchValues hd n (c.weightedSupport b) (q) =
      stalkResidue (pointOfHeightOnePrime a.branch) (n + 1)
        (Weighted.flagSymbol x a (RingMilnor.map (X.presheaf.germ c.U x c.h).hom n b)) := by
  intro hv
  rw [branchValues_apply]
  refine (congrArg (codimOneResidueEquiv (pointOfHeightOnePrime a.branch) (n + 1))
    (component_pairCech (P := c.flagPair) (F := M n) c.s_le c.cover.ge (q) hd c.mem_s
      c.generic_mem_overlap (milnorOpenSection c.overlap (n + 2) (c.weightedSymbol b)))).trans ?_
  rw [← c.generic_weightedSection b]
  refine Eq.trans ?_ (codimOneResidueEquiv_milnor (pointOfHeightOnePrime a.branch)
    (n := n + 1) _)
  exact congrArg (fun z => codimOneResidueEquiv (pointOfHeightOnePrime a.branch) (n + 1)
    (codimOneBoundary (M n) (pointOfHeightOnePrime a.branch) z))
      ((milnorGenericEquiv X (n + 2)).symm_apply_apply _).symm

theorem weightedSupport_other (b : K Γ(X, c.U) n) (p : Branch x) (e : p ≠ (q)) :
    branchValues hd n (c.weightedSupport b) p = 0 := by
  have hp : p.val ∈ c.flagPair.lower := by
    by_contra hn
    exact e (Subtype.ext ((c.not_mem_t_iff p).mp hn))
  rw [branchValues_apply, weightedSupport, component_class, project_eq_zero_of_mem p hd hp,
    map_zero]

theorem surfaceEquiv_weightedCech [IsRegularLocalRing (X.presheaf.stalk x)]
    (b : K Γ(X, c.U) n) :
    surfaceEquiv hd n (germ (M n) x c.h 1 (c.weightedCech b)) =
      Gersten.flagClass a n (RingMilnor.map (X.evaluation c.U x c.h).hom n b) := by
  classical
  let := Branch.dvr (q)
  rw [← c.forget_weightedSupport, Weighted.surfaceEquiv_forgetPairs, ← c.residue_germ]
  refine Eq.trans (congrArg (fun z => QuotientAddGroup.mk (Weighted.stalkDivisorEquiv x n z))
    ?_) (Weighted.class_flagSymbol x a _)
  apply DFinsupp.ext
  intro p
  by_cases e : p = (q)
  · subst p
    erw [DirectSum.of_eq_same]
    exact c.weightedSupport_branch hd b
  · erw [DirectSum.of_eq_of_ne _ _ _ e]
    exact c.weightedSupport_other hd b p e

theorem flagGerm_evaluation [IsRegularLocalRing (X.presheaf.stalk x)] (b : K Γ(X, c.U) n) :
    flagGerm hd a n (RingMilnor.map (X.evaluation c.U x c.h).hom n b) =
      germ (M n) x c.h 1 (c.weightedCech b) := by
  apply (surfaceEquiv hd n).injective
  rw [LocalConiveau.surfaceEquiv_flagGerm, c.surfaceEquiv_weightedCech]

end FlagChart

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
