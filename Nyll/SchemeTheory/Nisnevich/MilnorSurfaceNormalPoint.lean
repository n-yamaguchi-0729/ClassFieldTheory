/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceNormalApproximation
public import Nyll.SchemeTheory.Nisnevich.PunctureChartBranches
public import Nyll.SchemeTheory.Nisnevich.PunctureRelativePoint

/-! # Generation and moving of relative cohomology at a normal surface point

The simultaneous approximation theorem on a normal chart produces all
punctured germs by pullback. Consequently the interior branches generate
the relative point group even if the boundary is singular.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Order Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

open RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] IsNormal.stalk_normal smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} [IsIntegral X] [IsNoetherian X] [IsNormal X]

section Chart

variable {P : X.Etale} {y : P.left} [IsIntegral P.left] [IsNoetherian P.left] [IsNormal P.left]
    (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)
    (c : PointExcision (schemeMap P) x y) (hd : coheight x = 2) (he : coheight y = 2)

local notation "L" => I.comap (schemeMap P)
local notation "J" => IdealSheafData.stalkIdeal (I.comap (schemeMap P)) y

include hi in
theorem exists_interior_pull_of_normal (z : BranchTerms (J)) :
    ∃ b : BranchTerms (I.stalkIdeal x), chartBranchPull I c hd he b - z ∈ branchRelations (J) := by
  obtain rfl : x = schemeMap P y := c.over.symm
  obtain ⟨b, hb⟩ := Branch.exists_pullTerms_of_normal (schemeMap P) I c he z
  refine ⟨b, mem_branchRelations_of_forall_put (J) _ ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨q₀, rfl⟩ := (heightOnePrimeEquivCoheightOneGenerization y).symm.surjective p
  let q : Branch y := q₀
  have hq := (q.mem_support_iff (L)).not.mpr hp
  have h := hb q hq
  dsimp only at h
  rw [← term_chartBranchPull I hi c hd he q hq b, Branch.term,
    AddEquiv.apply_symm_apply] at h
  exact h

include hi hd he in
theorem relativeGermPull_surjective_of_normal :
    Function.Surjective (germPull (restrictRelativeIso P (symbolsFunctor 2) I) c 1) := by
  intro a
  have hl := generic_not_mem_comap I hi P
  obtain ⟨z, rfl⟩ := interiorGerm_surjective he (L) hl a
  obtain ⟨b, hb⟩ := exists_interior_pull_of_normal I hi c hd he z
  refine ⟨interiorGerm hd I b, ?_⟩
  rw [germPull_interiorGerm_eq I c hd he, ← sub_eq_zero, ← map_sub, ← AddMonoidHom.mem_ker,
    interiorGerm_ker he (L) hl]
  exact hb

end Chart

variable (hd : coheight x = 2) (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

local notation "N" => relative (symbolsFunctor 2) I
local notation "J" => I.stalkIdeal x

include hi hd in
theorem relativeBoundary_surjective_of_normal : Function.Surjective (germBoundary (N) x 1) := by
  intro z
  obtain ⟨U, hu, a, rfl⟩ := exists_pointClass z
  obtain ⟨P, hI, hN, g, y, c, b, hb⟩ := exists_test_boundary hu a
  have hl : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian (schemeMap P)
  have hn : IsNoetherian P.left := {}
  have ho : IsNormal P.left := isNormal_of_etale (schemeMap P)
  obtain rfl : x = schemeMap P y := c.over.symm
  have he := (coheight_eq_of_etale (schemeMap P) y).symm.trans hd
  let t := restrictRelativeIso P (symbolsFunctor 2) I
  obtain ⟨d, e⟩ := relativeGermPull_surjective_of_normal I hi c hd he (chartGerm t y 1 b)
  exact ⟨d, germBoundary_of_chart t c hu g a b hb d e⟩

include hi in
theorem interiorPoint_surjective_of_normal : Function.Surjective (interiorPoint hd I) :=
  (relativeBoundary_surjective_of_normal hd I hi).comp (interiorGerm_surjective hd I hi)

include hi in
theorem exists_interiorPoint_avoiding_of_normal {S : Set (InteriorPrime (J))} (hS : S.Finite)
    (a : PointH (N) x 2) :
    ∃ b : BranchTerms (J), (∀ p ∈ S, b p = 0) ∧ interiorPoint hd I b = a := by
  obtain ⟨b, rfl⟩ := interiorPoint_surjective_of_normal hd I hi a
  obtain ⟨z, hz, he⟩ := exists_move_of_finite (J) hS b
  have eq := AddMonoidHom.mem_ker.mp (interiorPoint_relations hd I hi he)
  rw [map_sub, sub_eq_zero] at eq
  exact ⟨z, hz, eq.symm⟩

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
