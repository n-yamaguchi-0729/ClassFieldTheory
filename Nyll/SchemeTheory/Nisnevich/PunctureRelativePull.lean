/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureBranchPull
public import Nyll.SchemeTheory.Nisnevich.PunctureRelativeGerm
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePointedRelations

/-! # Surjectivity on punctured relative cohomology

After pulling the functions on the interior branches to a pointed
étale neighbourhood, each component can be prescribed up to a
principal unit for the induced modulus. Such simultaneous errors
are relations in the upstairs group. -/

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
    (c : PointExcision (schemeMap P) (schemeMap P y) y)
    (hd : coheight (schemeMap P y) = 2) (he : coheight y = 2)

local notation "R" => P.left.presheaf.stalk y
local notation "J" => IdealSheafData.stalkIdeal (I.comap (schemeMap P)) y
local notation "A" => I.stalkIdeal ((schemeMap P) y)

theorem germPull_interiorGerm (b : BranchTerms (A)) :
    germPull (t) c 1 (interiorGerm hd I b) =
      interiorGerm he (L) (interiorValue he (L) (pairPull (t) c 1 (interiorLift hd I b))) := by
  have e := noBoundary_pairPull I c hd he _ (noBoundary_interiorLift hd I b)
  rw [interiorGerm, AddMonoidHom.comp_apply, ← forgetPairs_pairPull (t) c hd,
    interiorGerm, AddMonoidHom.comp_apply, interiorLift_interiorValue he (L) _ e]

variable [UniqueFactorizationMonoid (P.left.presheaf.stalk y)]

include hi in
theorem exists_interior_pull (z : BranchTerms (J)) :
    ∃ b : BranchTerms (A),
      interiorValue he (L) (pairPull (t) c 1 (interiorLift hd I b)) - z ∈ branchRelations (J) := by
  obtain ⟨b, hb⟩ := Branch.exists_pullTerms (f) I c he z
  refine ⟨b, sub_mem_branchRelations_of_forall (J) _ _ ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨q₀, rfl⟩ := (heightOnePrimeEquivCoheightOneGenerization y).symm.surjective p
  let q : Branch y := q₀
  have hq := (q.mem_support_iff (L)).not.mpr hp
  have e := congrArg (q.unitOfPrime q.prime q.point_prime)
    (term_pairPull I hi c hd he q hq (interiorLift hd I b))
  rw [Branch.term, AddEquiv.apply_symm_apply, interiorValue_interiorLift] at e
  exact (congrArg (fun v => v - z ⟨q.prime, (q.mem_support_iff (L)).not.mp hq⟩ ∈
    branchPrincipal (J) q.prime) e).mpr (hb q hq)

include hi hd he in
theorem relativeGermPull_surjective : Function.Surjective (germPull (t) c 1) := by
  intro a
  obtain ⟨z, rfl⟩ := interiorGerm_surjective he (L) (lh) a
  obtain ⟨b, hb⟩ := exists_interior_pull I hi c hd he z
  refine ⟨interiorGerm hd I b, ?_⟩
  rw [germPull_interiorGerm I c hd he, ← sub_eq_zero, ← map_sub, ← AddMonoidHom.mem_ker,
    interiorGerm_ker he (L) (lh)]
  exact hb

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
