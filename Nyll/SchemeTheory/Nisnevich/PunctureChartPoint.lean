/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureRelativeKernel

/-! # The map from chart branches to a local cohomology group

The punctured germ of a pointed chart is a quotient of the base germ.
The local boundary on the base therefore descends to the chart and
yields a map on its branch functions. Its values agree with the
original boundary on pulled-back functions. -/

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

omit [IsIntegral X] [IsIntegral P.left] [IsNoetherian X] [IsNormal X] [IsNoetherian P.left]
  [IsNormal P.left] in
theorem germPull_ker_le : (germPull (t) c 1).ker ≤ (germBoundary (N) x 1).ker :=
  fun a ha => germBoundary_zero_of_germPull_eq_zero (t) c a ha

variable [IsRegularLocalRing (X.presheaf.stalk x)]

attribute [local instance] IsRegularLocalRing.uniqueFactorizationMonoid

include hi hd he in
theorem chartGerm_surjective : Function.Surjective (germPull (t) c 1) := by
  obtain rfl : x = (f) y := c.over.symm
  have := stalk_regular (f) y
  exact relativeGermPull_surjective I hi c hd he

/-- The local boundary on the base evaluated on a chart germ. -/
def chartLocalBoundary : Germ (M) y 1 →+ PointH (N) x 2 :=
  (germPull (t) c 1).liftOfSurjective (chartGerm_surjective I hi c hd he)
    ⟨_, germPull_ker_le I c⟩

theorem chartLocalBoundary_germPull (a : Germ (N) x 1) :
    chartLocalBoundary I hi c hd he (germPull (t) c 1 a) = germBoundary (N) x 1 a :=
  let h := chartGerm_surjective I hi c hd he
  (germPull (t) c 1).liftOfRightInverse_comp_apply
    (Function.surjInv h) (Function.rightInverse_surjInv h) ⟨_, germPull_ker_le I c⟩ a

/-- Evaluate interior functions on the chart in local cohomology on the base. -/
def chartInteriorPoint : BranchTerms (B) →+ PointH (N) x 2 :=
  (chartLocalBoundary I hi c hd he).comp (interiorGerm he (L))

theorem chartInteriorPoint_pull (b : BranchTerms (J)) :
    chartInteriorPoint I hi c hd he (chartBranchPull I c hd he b) = interiorPoint hd I b := by
  rw [chartInteriorPoint, AddMonoidHom.comp_apply, ← germPull_interiorGerm_eq I c hd he]
  exact chartLocalBoundary_germPull I hi c hd he _

theorem chartInteriorPoint_relations :
    branchRelations (B) ≤ (chartInteriorPoint I hi c hd he).ker := by
  intro b hb
  rw [← interiorGerm_ker he (L) (lh), AddMonoidHom.mem_ker] at hb
  rw [AddMonoidHom.mem_ker, chartInteriorPoint, AddMonoidHom.comp_apply, hb, map_zero]

theorem chartInteriorPoint_surjective : Function.Surjective (chartInteriorPoint I hi c hd he) := by
  intro a
  obtain ⟨b, rfl⟩ := interiorPoint_surjective hd I hi a
  exact ⟨_, chartInteriorPoint_pull I hi c hd he b⟩

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
