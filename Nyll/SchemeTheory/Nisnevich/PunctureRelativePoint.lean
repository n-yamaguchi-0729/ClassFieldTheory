/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureRelativePull
public import Nyll.SchemeTheory.Nisnevich.PunctureTransfer
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceEtaleFlag

/-! # Generation of local relative cohomology at a regular surface point

Every degree-two class is the boundary of a punctured germ, since
pointed étale charts permit approximation of their interior functions.
Thus interior functions generate the local cohomology even at a point
of the modulus. The simultaneous residue relations vanish, and any
finite set of interior branches may be avoided. -/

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

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] (hd : coheight x = 2)
    (I : X.IdealSheafData)

local notation "M" => absolute (symbolsFunctor 2) X
local notation "N" => relative (symbolsFunctor 2) I
local notation "ι" => kernel.ι (reduce (symbolsFunctor 2) I)
local notation "η" => genericPoint X
local notation "R" => X.presheaf.stalk x
local notation "J" => I.stalkIdeal x

/-- The sum of the local boundaries of a finite family of interior functions. -/
def interiorPoint : BranchTerms (J) →+ PointH (N) x 2 :=
  (germBoundary (N) x 1).comp (interiorGerm hd I)

variable (hi : genericPoint X ∉ I.support)

include hi in
theorem interiorPoint_relations : branchRelations (J) ≤ (interiorPoint hd I).ker := by
  intro b hb
  rw [← interiorGerm_ker hd I hi, AddMonoidHom.mem_ker] at hb
  rw [AddMonoidHom.mem_ker, interiorPoint, AddMonoidHom.comp_apply, hb, map_zero]

variable [IsRegularLocalRing (X.presheaf.stalk x)]

attribute [local instance] IsRegularLocalRing.uniqueFactorizationMonoid

include hi hd in
theorem relativeBoundary_surjective : Function.Surjective (germBoundary (N) x 1) := by
  intro z
  obtain ⟨U, hu, a, rfl⟩ := exists_pointClass z
  obtain ⟨P, hI, hN, g, y, c, b, hb⟩ := exists_test_boundary hu a
  have hl : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian (schemeMap P)
  have hn : IsNoetherian P.left := {}
  have ho : IsNormal P.left := isNormal_of_etale (schemeMap P)
  obtain rfl : x = schemeMap P y := c.over.symm
  have hr := stalk_regular (schemeMap P) y
  have he := (coheight_eq_of_etale (schemeMap P) y).symm.trans hd
  let t := restrictRelativeIso P (symbolsFunctor 2) I
  obtain ⟨d, e⟩ := relativeGermPull_surjective I hi c hd he (chartGerm t y 1 b)
  exact ⟨d, germBoundary_of_chart t c hu g a b hb d e⟩

include hi in
theorem interiorPoint_surjective : Function.Surjective (interiorPoint hd I) :=
  (relativeBoundary_surjective hd I hi).comp (interiorGerm_surjective hd I hi)

include hi in
theorem exists_interiorPoint_avoiding {S : Set (InteriorPrime (J))} (hS : S.Finite)
    (a : PointH (N) x 2) :
    ∃ b : BranchTerms (J), (∀ p ∈ S, b p = 0) ∧ interiorPoint hd I b = a := by
  obtain ⟨b, rfl⟩ := interiorPoint_surjective hd I hi a
  obtain ⟨z, hz, he⟩ := exists_move_of_finite (J) hS b
  have eq := AddMonoidHom.mem_ker.mp (interiorPoint_relations hd I hi he)
  rw [map_sub, sub_eq_zero] at eq
  exact ⟨z, hz, eq.symm⟩

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
