/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureChartBranches
public import Nyll.SchemeTheory.Nisnevich.PunctureRelativePoint
public import Nyll.SchemeTheory.Nisnevich.PunctureKernelChart

/-! # Relations in relative local cohomology on a surface

A finite sum of interior functions represents zero in degree-two
local cohomology precisely when it becomes a tuple of residues
of an admissible rational symbol on a pointed étale neighbourhood.
In particular the kernel is accounted for by actual branch relations
after passage to a single Nisnevich chart. -/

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

variable (hi : genericPoint X ∉ I.support)

include hi in
theorem interiorPoint_eq_zero_iff_exists_chart (b : BranchTerms (J)) :
    interiorPoint hd I b = 0 ↔
      ∃ (P : X.Etale) (_ : IsIntegral P.left) (_ : IsNoetherian P.left) (_ : IsNormal P.left)
        (y : P.left) (c : PointExcision (schemeMap P) x y) (he : coheight y = 2),
          chartBranchPull I c hd he b ∈ branchRelations ((I.comap (schemeMap P)).stalkIdeal y) := by
  constructor
  · intro h
    obtain ⟨P, hI, hN, ho, y, c, hv⟩ :=
      (germBoundary_eq_zero_iff_exists_chart (n := 0) (interiorGerm hd I b)).mp h
    have he : coheight y = 2 := (coheight_eq_of_etale (schemeMap P) y).symm.trans
      ((congrArg coheight c.over).trans hd)
    exact ⟨P, hI, hN, ho, y, c, he, (chartBranchPull_mem_iff I hi c hd he b).mpr
      (hv _ (restrictRelativeIso P (symbolsFunctor 2) I))⟩
  · rintro ⟨P, _, _, _, y, c, he, h⟩
    exact germBoundary_zero_of_germPull_eq_zero (restrictRelativeIso P (symbolsFunctor 2) I)
      c (interiorGerm hd I b) ((chartBranchPull_mem_iff I hi c hd he b).mp h)

include hi in
theorem interiorPoint_eq_zero_iff_exists_residues (b : BranchTerms (J)) :
    interiorPoint hd I b = 0 ↔
      ∃ (P : X.Etale) (_ : IsIntegral P.left) (_ : IsNoetherian P.left) (_ : IsNormal P.left)
        (y : P.left) (c : PointExcision (schemeMap P) x y) (he : coheight y = 2)
        (a : K P.left.functionField 2),
          (∀ q : Branch y, q.val ∈ (I.comap (schemeMap P)).support →
            a ∈ stalkCongruence (I.comap (schemeMap P)) q.val 2) ∧
          restrictResidues ((I.comap (schemeMap P)).stalkIdeal y)
            (residues (P.left.presheaf.stalk y) (stalkFunctionEquiv y a)) =
              chartBranchPull I c hd he b := by
  rw [interiorPoint_eq_zero_iff_exists_chart hd I hi]
  constructor
  · rintro ⟨P, hI, hN, ho, y, c, he, h⟩
    obtain ⟨a, ha, e⟩ := (mem_branchRelations_iff _ _).mp h
    obtain ⟨v, rfl⟩ := (stalkFunctionEquiv y).surjective a
    exact ⟨P, hI, hN, ho, y, c, he, v, (mem_modulusMap_iff _ v).mp ha, e⟩
  · rintro ⟨P, hI, hN, ho, y, c, he, a, ha, e⟩
    exact ⟨P, hI, hN, ho, y, c, he,
      (mem_branchRelations_iff _ _).mpr ⟨_, (mem_modulusMap_iff _ a).mpr ha, e⟩⟩

include hi in
theorem exists_affine_chart_of_interiorPoint_eq_zero (b : BranchTerms (J))
    (h : interiorPoint hd I b = 0) :
    ∃ (P : X.Etale) (_ : IsAffine P.left) (_ : IsIntegral P.left) (_ : IsNoetherian P.left)
      (_ : IsNormal P.left) (y : P.left) (c : PointExcision (schemeMap P) x y)
      (he : coheight y = 2),
        chartBranchPull I c hd he b ∈ branchRelations ((I.comap (schemeMap P)).stalkIdeal y) := by
  obtain ⟨P, hA, hI, hN, ho, y, c, hv⟩ :=
    exists_affine_chart_of_germBoundary_eq_zero (n := 0) (interiorGerm hd I b) h
  have he : coheight y = 2 := (coheight_eq_of_etale (schemeMap P) y).symm.trans
    ((congrArg coheight c.over).trans hd)
  exact ⟨P, hA, hI, hN, ho, y, c, he, (chartBranchPull_mem_iff I hi c hd he b).mpr
    (hv _ (restrictRelativeIso P (symbolsFunctor 2) I))⟩

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
