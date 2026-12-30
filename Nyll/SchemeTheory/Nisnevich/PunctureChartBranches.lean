/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureRelativePull

/-! # Branch functions on a pointed étale chart

The pullback of a supported class on the puncture induces a pullback
of interior functions. Its coordinates are extension of scalars on
each branch. Membership in the branch relations after pullback is
equivalent to vanishing of the pulled-back punctured germ. -/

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
open Stacks.Chow RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] IsNormal.stalk_normal

variable {P : X.Etale} {D : P.left.Opens} {y : P.left}
    [IsIntegral X] [IsIntegral P.left] (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

local notation "f" => schemeMap P
local notation "L" => I.comap (schemeMap P)
local notation "lh" => generic_not_mem_comap I hi P
local notation "N" => relative (symbolsFunctor 2) I
local notation "M" => relative (symbolsFunctor 2) (I.comap (schemeMap P))
local notation "t" => restrictRelativeIso P (symbolsFunctor 2) I

variable [IsNoetherian X] [IsNormal X] [IsNoetherian P.left] [IsNormal P.left]
    (c : PointExcision (schemeMap P) x y)
    (hd : coheight x = 2) (he : coheight y = 2)

local notation "J" => I.stalkIdeal x
local notation "B" => IdealSheafData.stalkIdeal (I.comap (schemeMap P)) y

/-- Pullback of the tuple of interior functions to a pointed étale chart. -/
def chartBranchPull : BranchTerms (J) →+ BranchTerms (B) :=
  (interiorValue he (L)).comp ((pairPull (t) c 1).comp (interiorLift hd I))

theorem germPull_interiorGerm_eq (b : BranchTerms (J)) :
    germPull (t) c 1 (interiorGerm hd I b) = interiorGerm he (L) (chartBranchPull I c hd he b) := by
  obtain rfl : x = (f) y := c.over.symm
  exact germPull_interiorGerm I c hd he b

include hi in
theorem chartBranchPull_mem_iff (b : BranchTerms (J)) :
    chartBranchPull I c hd he b ∈ branchRelations (B) ↔
      germPull (t) c 1 (interiorGerm hd I b) = 0 := by
  rw [← interiorGerm_ker he (L) (lh), AddMonoidHom.mem_ker, germPull_interiorGerm_eq I c hd he]

include hi in
theorem chartBranchPull_relations {b : BranchTerms (J)} (hb : b ∈ branchRelations (J)) :
    chartBranchPull I c hd he b ∈ branchRelations (B) := by
  rw [chartBranchPull_mem_iff I hi c hd he]
  rw [← interiorGerm_ker hd I hi, AddMonoidHom.mem_ker] at hb
  rw [hb, map_zero]

include hi in
theorem term_chartBranchPull (e : PointExcision (schemeMap P) ((schemeMap P) y) y)
    (h₀ : coheight ((schemeMap P) y) = 2) (he : coheight y = 2)
    (q : Branch y) (h : q.val ∉ (L).support) (b : BranchTerms (I.stalkIdeal ((f) y))) :
    Branch.term (L) (chartBranchPull I e h₀ he b) q h =
      Branch.pullUnit (f) q rfl
        (Branch.term I b (q.map (f)) (Branch.map_notMem (f) I q h)) := by
  exact (term_pairPull I hi e h₀ he q h (interiorLift h₀ I b)).trans
    (congrArg (fun z => Branch.pullUnit (f) q rfl
      (Branch.term I z (q.map (f)) (Branch.map_notMem (f) I q h)))
      (interiorValue_interiorLift h₀ I b))

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
