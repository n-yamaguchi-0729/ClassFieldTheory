/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureCech
public import Nyll.SchemeTheory.Nisnevich.PunctureCohomology
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceEtaleSection

/-! # A local orientation from two regular parameters

The symbol of two parameters on the intersection of their principal
opens represents order one on the puncture. The computation first
identifies its supported residue in the direct sum of the branches. -/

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

variable [IsIntegral X] [IsNoetherian X]

local notation "M" => absolute (symbolsFunctor 2) X
local notation "R" => X.presheaf.stalk x

open Stacks.Chow

namespace FlagChart

variable {a : ParameterFlag (X.presheaf.stalk x)} (c : FlagChart x a)

/-- Use the first parameter to specify a supported class. -/
def flagPair : Pair x :=
  ⟨c.U, X.basicOpen c.t, c.h, c.generic_mem_overlap.1, c.t_le⟩

/-- The two-open class of the symbol of the two parameters. -/
def cech : OpenH (M) (c.U ⊓ awayPoint x) 1 :=
  binaryCech c.t_le c.s_le c.cover.ge (M) (milnorOpenSection c.overlap 2 (symbol c.b))

/-- The supported representative before forgetting the first divisor. -/
def supportedClass : PairGerm (M) x 1 :=
  pairClass (M) c.flagPair 1 (pairCech (P := c.flagPair) c.s_le c.cover.ge (M)
    (milnorOpenSection c.overlap 2 (symbol c.b)))

theorem forget_supportedClass : forgetPairs (M) x 1 c.supportedClass = germ (M) x c.h 1 c.cech :=
  forgetPairs_pairCech (P := c.flagPair) (F := M) c.s_le c.cover.ge
    (milnorOpenSection c.overlap 2 (symbol c.b))

variable [IsNormal X] (hd : coheight x = 2)

local notation "q" => heightOnePrimeEquivCoheightOneGenerization x a.branch

theorem divisorEquiv_branch :
    let : IsDiscreteValuationRing (X.presheaf.stalk (pointOfHeightOnePrime a.branch)) :=
      Branch.dvr (q)
    divisorEquiv hd c.supportedClass (q) =
      stalkResidue (pointOfHeightOnePrime a.branch) 1 (flagSymbol x a) := by
  intro hv
  rw [divisorEquiv_apply]
  refine (congrArg (codimOneResidueEquiv (pointOfHeightOnePrime a.branch) 1)
    (component_pairCech (P := c.flagPair) (F := M) c.s_le c.cover.ge (q) hd c.mem_s
      c.generic_mem_overlap (milnorOpenSection c.overlap 2 (symbol c.b)))).trans ?_
  refine Eq.trans ?_ (codimOneResidueEquiv_milnor (pointOfHeightOnePrime a.branch)
    (n := 1) (flagSymbol x a))
  rw [← c.generic_milnorOpenSection]
  exact congrArg (fun z => codimOneResidueEquiv (pointOfHeightOnePrime a.branch) 1
    (codimOneBoundary (M) (pointOfHeightOnePrime a.branch) z))
      ((milnorGenericEquiv X 2).symm_apply_apply _).symm

theorem divisorEquiv_other (p : Branch x) (e : p ≠ (q)) :
    divisorEquiv hd c.supportedClass p = 0 := by
  have hp : p.val ∈ c.flagPair.lower := by
    by_contra hn
    exact e (Subtype.ext ((c.not_mem_t_iff p).mp hn))
  rw [divisorEquiv_apply, supportedClass, component_class, project_eq_zero_of_mem p hd hp,
    map_zero]

theorem residueEquiv_supportedClass : residueEquiv hd c.supportedClass = a.generator := by
  classical
  let := Branch.dvr (q)
  refine Eq.trans (congrArg (stalkDivisorEquiv x) ?_) (stalkDivisorEquiv_flagSymbol x a)
  apply DFinsupp.ext
  intro p
  by_cases e : p = (q)
  · subst p
    erw [DirectSum.of_eq_same]
    exact c.divisorEquiv_branch hd
  · erw [DirectSum.of_eq_of_ne _ _ _ e]
    exact c.divisorEquiv_other hd p e

theorem germOrder_cech [IsRegularLocalRing (X.presheaf.stalk x)] :
    germOrder hd (germ (M) x c.h 1 c.cech) = 1 := by
  rw [← c.forget_supportedClass, germOrder_forgetPairs, c.residueEquiv_supportedClass,
    a.cycle_generator]

end FlagChart

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
